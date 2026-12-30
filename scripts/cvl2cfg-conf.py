"""First half of cvl2cfg.sh for a .conf file: checks its options, copies the project and writes the .conf that Certora runs.

cvl2cfg-conf.py <file.conf> <dir>    writes <dir>/run.conf and prints the name of the contract and the Solidity compiler
Exit code 1: the file is malformed. 4: an option is not supported. 2: anything else.
"""
import json, os, re, shutil, sys
import json5

# Options that say what to check, and how to compile it.
KEPT = set('''files verify msg rule exclude_rule method exclude_method parametric_contracts link struct_link address
    contract_extensions contract_extensions_override storage_extension_harnesses storage_extension_annotation prototype
    solc solc_map solc_via_ir solc_via_ir_map solc_experimental_via_ir solc_evm_version solc_evm_version_map compiler_map
    solc_allow_path solc_optimize solc_optimize_map solc_args packages packages_path strict_solc_optimizer
    disable_solc_optimizers yul_abi yul_optimizer_steps no_memory_safe_autofinders ignore_solidity_warnings
    loop_iter hashing_length_bound dynamic_bound contract_recursion_limit summary_recursion_limit max_graph_depth
    multi_assert_check independent_satisfy'''.split())
# Options about solving, reporting and Certora's cloud. The verdict of Ultimate does not depend on them.
IGNORED = set('''server prover_version wait_for_results run_source url_visibility process debug show_debug_topics debug_topics
    version smt_timeout global_timeout cloud_global_timeout rule_sanity multi_example split_rules max_concurrent_rules
    use_per_rule_cache cache build_cache build_dir disable_auto_cache_key_gen group_id protocol_name protocol_author
    short_output coverage_info save_verifier_results queue_wait_minutes max_poll_minutes log_query_frequency_seconds
    max_attempts_to_fetch_output delay_fetch_output_seconds java_args disable_local_typechecking
    no_calltrace_storage_information precise_bitwise_ops smt_use_bv nondet_difficult_funcs nondet_minimal_difficulty
    mutations assert_autofinder_success assert_source_finders_success dump_asts dump_cvl_ast'''.split())
SOURCES = ('.sol', '.spec', '.json', '.txt', '.toml')
NOT_SOURCES = re.compile(r'^(\.git|\.certora_internal|\.certora_sources|emv-.*)$')


def die(code, msg):
    print(f'cvl2cfg: {msg}', file=sys.stderr)
    sys.exit(code)


def read(path):
    try:
        with open(path, encoding='utf-8') as f:
            conf = json5.load(f, allow_duplicate_keys=False, parse_int=str)
    except (ValueError, RecursionError) as e:
        die(1, f'{path} is malformed: {e}')
    except OSError as e:
        die(2, f'cannot read {path}: {e.strerror}')
    if not isinstance(conf, dict):
        die(1, f'{path} is malformed: it is no object')
    return conf


def root_of(path, needed):
    """Paths in a .conf are relative to the directory Certora is started in: the closest one above the file that has them all."""
    d = first = os.path.dirname(os.path.realpath(path))
    while not all(os.path.isfile(os.path.join(d, n)) for n in needed):
        if d == os.path.dirname(d):
            die(1, f'no directory above {path} has all its files; missing in {first}: '
                   + ', '.join(n for n in needed if not os.path.isfile(os.path.join(first, n))))
        d = os.path.dirname(d)
    return d


def main():
    path, out = sys.argv[1:]
    conf = read(path)
    if 'override_base_config' in conf:
        base = conf.pop('override_base_config')
        d = root_of(path, [base])
        conf = {**read(os.path.join(d, base)), **conf}
    files, verify = conf.get('files'), conf.get('verify')
    if not isinstance(files, list) or not files or not all(isinstance(f, str) for f in files):
        die(1, f'{path} has no list "files"')
    if not isinstance(verify, str) or ':' not in verify:
        die(1, f'{path} needs "verify": "<contract>:<spec>"')
    name, spec = verify.split(':', 1)
    kept, ignored, refused = {}, [], []
    for k, v in conf.items():
        off = v in (False, 'false', 'none', None, [], '')
        if k in KEPT:
            kept[k] = v
        elif k.startswith('optimistic_') and not off:
            # An assumption that is not checked. Without it a proof still holds, and beyond the limit the answer is unknown.
            ignored.append(k)
        elif off or k in IGNORED:
            continue
        else:
            refused.append(k)
    if refused:
        die(4, f'unsupported options in {os.path.basename(path)}: ' + ', '.join(refused))
    if ignored:
        print('cvl2cfg: not assumed, although the .conf says so: ' + ', '.join(ignored), file=sys.stderr)

    solc, own = kept.get('solc'), os.environ.get('SOLC')
    if not (solc and shutil.which(solc)):
        found = shutil.which(own or 'solc')
        if not found:
            die(2, f'no Solidity compiler {solc or "solc"}, set SOLC')
        if solc:
            print(f'cvl2cfg: no compiler {solc}, using {found}', file=sys.stderr)
        solc = found
    if not ({'solc_map', 'compiler_map'} & set(kept)):
        kept['solc'] = shutil.which(solc)

    needed = [re.sub(r'(\.sol):\w+$', r'\1', f) for f in files] + [spec]
    root = root_of(path, needed)
    for d, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if not NOT_SOURCES.match(x) and os.path.realpath(os.path.join(d, x)) != os.path.realpath(out)]
        for n in names:
            if n.endswith(SOURCES) and os.path.isfile(os.path.join(d, n)):
                to = os.path.join(out, os.path.relpath(d, root))
                os.makedirs(to, exist_ok=True)
                shutil.copy(os.path.join(d, n), to)
    with open(os.path.join(out, 'run.conf'), 'w') as f:
        json.dump(kept, f, indent=1)
    print(name)
    print(shutil.which(solc))


main()
