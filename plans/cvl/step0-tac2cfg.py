"""Throwaway: straight subset of a POSTDSA .tac dump -> cfg-smt (integer mode). Fails on anything unknown."""
import re, sys, json
src, out = sys.argv[1:3]; text = open(src).read()
W = 2**256
def bad(m): sys.exit("UNSUPPORTED: " + m)
sorts = {}
for l in text[:text.index("\nProgram {")].splitlines():
    m = re.match(r"^\t([^\s:]+):(bv\d+|int|bool|wordmap|bytemap|ghostmap\((.*?)\))(:\d+)?$", l)
    if m: sorts[m[1]] = m[2]
def dims(s):                       # (number of keys, element sort) of a map
    if s in ("wordmap", "bytemap"): return 1, "bv256"
    ks, r = s[9:-1].split("->"); return len(ks.split("*")), r
def smt(s):
    if s == "bool": return "Bool"
    if s == "int" or s.startswith("bv"): return "Int"
    n, r = dims(s); return "(Array Int " * n + smt(r) + ")" * n
q = lambda v: "|" + v + "|"
TOK = re.compile(r"\s*(->|[()]|[^\s()]+)")
def parse(s):
    t = TOK.findall(s); p = 0
    def atom():
        nonlocal p
        x = t[p]; p += 1
        if x in "()->": bad("syntax near " + " ".join(t[p-1:p+5]))
        if p < len(t) and t[p] == "(":
            if re.fullmatch(r"0x[0-9a-f]+", x) and t[p+1] == "int": p += 3; return x
            p += 1; a = []
            if x == "MapDefinition":
                v = t[p]; assert t[p+1] == "->"; p += 2; b = atom(); k = t[p]; p += 2
                return ["MapDefinition", v.split(":")[0], b, k]
            while t[p] != ")": a.append(atom())
            p += 1; return [x] + a
        return x
    r = atom()
    if p != len(t): bad("rest after expression: " + s)
    return r
defs = {}; used = []               # map definitions; word-valued selects of the current command
OPS = {"LAnd": "and", "LOr": "or", "LNot": "not", "Eq": "=", "Ge": ">=", "Le": "<=", "Lt": "<", "Gt": ">", "Ite": "ite",
       "IntAdd": "+", "IntSub": "-", "IntMul": "*"}
def tr(e, env):
    if isinstance(e, str):
        if e in ("true", "false"): return e
        if re.fullmatch(r"0x[0-9a-f]+", e): return str(int(e, 16))
        n = e if e in env or e in sorts else re.sub(r":\d+$", "", e)
        if n in env: return env[n]
        if n not in sorts: bad("name " + e)
        return q(n)
    op = e[0]
    if op == "Select":
        b, ks = e, []
        while isinstance(b, list) and b[0] == "Select": ks.insert(0, b[2]); b = b[1]
        if not isinstance(b, str): bad("select from " + str(b)[:60])
        n = re.sub(r":\d+$", "", b)
        if n in defs:
            v, body = defs[n]; return tr(body, {**env, v: tr(ks[0], env)})
        r = q(n)
        for k in ks: r = f"(select {r} {tr(k, env)})"
        d, el = dims(sorts[n])
        if len(ks) != d: bad("partial select")
        if el.startswith("bv"): used.append((r, 2**int(el[2:])))
        return r
    if op == "Store":
        if len(e) != 4: bad("store arity")
        return f"(store {tr(e[1], env)} {tr(e[2], env)} {tr(e[3], env)})"
    if op == "Apply":
        if e[1].startswith("add_noofl_256"): return f"(< (+ {tr(e[2], env)} {tr(e[3], env)}) {W})"
        if not e[1].startswith("safe_math_narrow_bv256"): bad("function " + e[1])
        return tr(e[2], env)
    if op not in OPS: bad("operator " + op)
    return f"({OPS[op]} " + " ".join(tr(a, env) for a in e[1:]) + ")"
locs, edges, n = [], [], 0
def loc(id, **k): locs.append({"id": id, **k}); return id
def fresh():
    global n; n += 1; return loc(f"l{n}")
rng = lambda t, w=W: f"(and (<= 0 {t}) (< {t} {w}))"
blocks = re.findall(r"\tBlock (\S+) Succ \[(.*?)\] \{\n(.*?)\n\t\}", text[text.index("\nProgram {"):], re.S)
for b, _, _ in blocks: loc("b" + b)
assigned = set(re.findall(r"\n\t\tAssign(?:Exp|Havoc)Cmd(?::\d+)? (\S+?):?\d*(?=\s)", text))
init = loc("init"); cur = init
def step(**k):
    global cur
    t = fresh(); edges.append({"from": cur, "to": t, **k}); cur = t
def expr(s):                       # translate and assume the ranges of the words read from maps
    used.clear(); t = tr(parse(s), {})
    for r, w in dict.fromkeys(used): step(assume=rng(r, w))
    return t
for v, s in sorts.items():         # words that are read but never assigned
    if s.startswith("bv") and v not in assigned: step(assume=rng(q(v), 2**int(s[2:])))
edges.append({"from": cur, "to": "b" + blocks[0][0], "assume": "true"})
for b, succ, body in blocks:
    cur = "b" + b; succ = succ.replace(",", " ").split()
    if len(succ) > 1: bad("branch in block " + b)
    for l in body.splitlines():
        m = re.match(r"\t\t(\w+)(?::\d+)?(?: (.*))?$", l); c, a = m[1], (m[2] or "").strip()
        if c in ("AnnotationCmd", "LabelCmd", "NopCmd"): continue
        if c == "AssignHavocCmd":
            v = a if a in sorts else re.sub(r":\d+$", "", a); step(havoc=[q(v)])
            if sorts[v].startswith("bv"): step(assume=rng(q(v), 2**int(sorts[v][2:])))
        elif c == "AssignExpCmd":
            l_, r = a.split(" ", 1); v = l_ if l_ in sorts else re.sub(r":\d+$", "", l_); p = parse(r)
            if isinstance(p, list) and p[0] == "MapDefinition":
                if v in defs: bad("map defined twice"); 
                defs[v] = (p[1], p[2]); continue
            t = expr(r); step(assign={"variable": q(v), "term": t})
        elif c in ("AssumeCmd", "AssumeExpCmd", "AssumeNotCmd"):
            t = expr(re.sub(r'\s*"[^"]*"$', "", a)); step(assume=f"(not {t})" if c == "AssumeNotCmd" else t)
        elif c == "AssertCmd":
            m = re.match(r'(.*?) "(.*)"$', a); t = expr(m[1])
            if t != "true":
                e = loc(f"err{len(locs)}", error={"label": m[2], "kind": "assert"})
                edges.append({"from": cur, "to": e, "assume": f"(not {t})"})
        else: bad("command " + c)
    for x in succ: edges.append({"from": cur, "to": "b" + x, "assume": "true"})
ax = text[text.index("\nAxioms {")+9:text.index("\nMetas {")].strip(" \n}")
if ax: bad("axioms")
g = {"name": re.sub(r"\W", "_", src.split("PostdsaRule-")[-1][:-4]), "variables": [{"name": q(v), "sort": smt(s)} for v, s in sorts.items() if v not in defs],
     "axioms": [], "initial": init, "locations": locs, "edges": edges}
json.dump({"format": "cfg-smt", "version": 1, "source": src.split("/")[-1], "declarations": [], "graphs": [g]}, open(out, "w"), indent=1)
print(out.split("/")[-1], len(locs), "locations", len(edges), "edges", len(defs), "map definitions inlined")
