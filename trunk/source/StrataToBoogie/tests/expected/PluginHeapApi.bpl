type {:strata_type "arrow"} arrow $a0 $a1;
function {:strata_apply} $apply<a, b>($f: arrow a b, $x: a): b;
function {:strata_lambda} $lambda2($c0: Ref): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda2"} (forall $c0: Ref, $x$k: FieldId :: $apply($lambda2($c0), $x$k) == (false));
function {:strata_lambda} $lambda1(): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda1"} (forall $x$o: Ref :: $apply($lambda1(), $x$o) == ($lambda2($x$o)));
function {:strata_lambda} $lambda4($c0: Ref, $v0: Ref, $v1: FieldId): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda4"} (forall $c0: Ref, $v0: Ref, $v1: FieldId, $x$k: FieldId :: $apply($lambda4($c0, $v0, $v1), $x$k) == (($c0 == $v0) && ($x$k == $v1)));
function {:strata_lambda} $lambda3($v0: Ref, $v1: FieldId): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda3"} (forall $v0: Ref, $v1: FieldId, $x$o: Ref :: $apply($lambda3($v0, $v1), $x$o) == ($lambda4($x$o, $v0, $v1)));
function {:strata_lambda} $lambda6($c0: Ref, $v0: Ref): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda6"} (forall $c0: Ref, $v0: Ref, $x$k: FieldId :: $apply($lambda6($c0, $v0), $x$k) == ($c0 == $v0));
function {:strata_lambda} $lambda5($v0: Ref): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda5"} (forall $v0: Ref, $x$o: Ref :: $apply($lambda5($v0), $x$o) == ($lambda6($x$o, $v0)));
function {:strata_lambda} $lambda8($c0: Ref, $v0: [Ref]bool, $v1: FieldId): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda8"} (forall $c0: Ref, $v0: [Ref]bool, $v1: FieldId, $x$k: FieldId :: $apply($lambda8($c0, $v0, $v1), $x$k) == ($v0[$c0] && ($x$k == $v1)));
function {:strata_lambda} $lambda7($v0: [Ref]bool, $v1: FieldId): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda7"} (forall $v0: [Ref]bool, $v1: FieldId, $x$o: Ref :: $apply($lambda7($v0, $v1), $x$o) == ($lambda8($x$o, $v0, $v1)));
function {:strata_lambda} $lambda10($c0: Ref, $v0: Locs, $v1: Locs): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda10"} (forall $c0: Ref, $v0: Locs, $v1: Locs, $x$k: FieldId :: $apply($lambda10($c0, $v0, $v1), $x$k) == (Locs$2Emem($v0, $c0, $x$k) || Locs$2Emem($v1, $c0, $x$k)));
function {:strata_lambda} $lambda9($v0: Locs, $v1: Locs): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda9"} (forall $v0: Locs, $v1: Locs, $x$o: Ref :: $apply($lambda9($v0, $v1), $x$o) == ($lambda10($x$o, $v0, $v1)));
function {:strata_lambda} $lambda12($c0: Ref, $v0: $24__heapAlloc): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda12"} (forall $c0: Ref, $v0: $24__heapAlloc, $x$k: FieldId :: $apply($lambda12($c0, $v0), $x$k) == (!$24__heap$2EAlloc$2Eallocated($v0, $c0)));
function {:strata_lambda} $lambda11($v0: $24__heapAlloc): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda11"} (forall $v0: $24__heapAlloc, $x$o: Ref :: $apply($lambda11($v0), $x$o) == ($lambda12($x$o, $v0)));
function {:strata_lambda} $lambda14($c0: Ref, $v0: $24__heapAlloc, $v1: FieldId): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda14"} (forall $c0: Ref, $v0: $24__heapAlloc, $v1: FieldId, $x$k: FieldId :: $apply($lambda14($c0, $v0, $v1), $x$k) == ((!$24__heap$2EAlloc$2Eallocated($v0, $c0)) && ($x$k == $v1)));
function {:strata_lambda} $lambda13($v0: $24__heapAlloc, $v1: FieldId): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda13"} (forall $v0: $24__heapAlloc, $v1: FieldId, $x$o: Ref :: $apply($lambda13($v0, $v1), $x$o) == ($lambda14($x$o, $v0, $v1)));
function {:strata_lambda} $lambda16($c0: Ref, $v0: $24__heapAlloc): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda16"} (forall $c0: Ref, $v0: $24__heapAlloc, $x$k: FieldId :: $apply($lambda16($c0, $v0), $x$k) == (!$24__heap$2EAlloc$2Eallocated($v0, $c0)));
function {:strata_lambda} $lambda15($v0: $24__heapAlloc): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda15"} (forall $v0: $24__heapAlloc, $x$o: Ref :: $apply($lambda15($v0), $x$o) == ($lambda16($x$o, $v0)));
function {:strata_lambda} $lambda18($c0: Ref, $v0: $24__heapAlloc, $v1: FieldId): arrow FieldId bool;
axiom {:strata_lambda_def "$lambda18"} (forall $c0: Ref, $v0: $24__heapAlloc, $v1: FieldId, $x$k: FieldId :: $apply($lambda18($c0, $v0, $v1), $x$k) == ((!$24__heap$2EAlloc$2Eallocated($v0, $c0)) && ($x$k == $v1)));
function {:strata_lambda} $lambda17($v0: $24__heapAlloc, $v1: FieldId): arrow Ref (arrow FieldId bool);
axiom {:strata_lambda_def "$lambda17"} (forall $v0: $24__heapAlloc, $v1: FieldId, $x$o: Ref :: $apply($lambda17($v0, $v1), $x$o) == ($lambda18($x$o, $v0, $v1)));

type Tag;
type $24__heapRefToken;
type {:strata_datatype} Ref;
function {:strata_constructor} $24__heap$2Eref(tag: Tag, serial: int, token: $24__heapRefToken): Ref;
function {:strata_tester} Ref$2E$2Eis$24__heap$2Eref($x: Ref): bool;
function {:strata_selector} Ref$2E$2Etag($x: Ref): Tag;
function {:strata_selector} Ref$2E$2Eserial($x: Ref): int;
function {:strata_selector} Ref$2E$2Etoken($x: Ref): $24__heapRefToken;
const Ref$2Enull: Ref;
function Ref$2Etag(r: Ref): Tag { Ref$2E$2Etag(r) }
type {:strata_datatype} $24__heapAlloc;
function {:strata_constructor} $24__heap$2EMkAlloc(members: [Ref]bool): $24__heapAlloc;
function {:strata_tester} $24__heapAlloc$2E$2Eis$24__heap$2EMkAlloc($x: $24__heapAlloc): bool;
function {:strata_selector} $24__heapAlloc$2E$2Emembers($x: $24__heapAlloc): [Ref]bool;
function $24__heap$2EAlloc$2Eallocated(a: $24__heapAlloc, r: Ref): bool { (r != Ref$2Enull) && $24__heapAlloc$2E$2Emembers(a)[r] }
function $24__heap$2EAlloc$2Emark(a: $24__heapAlloc, r: Ref): $24__heapAlloc { $24__heap$2EMkAlloc($24__heapAlloc$2E$2Emembers(a)[r := true]) }
function $24__heap$2EAlloc$2EfreshFor(a: $24__heapAlloc, t: Tag, r: Ref): bool { ((r != Ref$2Enull) && (Ref$2Etag(r) == t)) && (!$24__heap$2EAlloc$2Eallocated(a, r)) }
function $24__heap$2EAlloc$2Egrows(a: $24__heapAlloc, b: $24__heapAlloc): bool { (forall p$q0: Ref :: (Ref$2E$2Eis$24__heap$2Eref(p$q0) && p$q0 == $24__heap$2Eref(Ref$2E$2Etag(p$q0), Ref$2E$2Eserial(p$q0), Ref$2E$2Etoken(p$q0)) && Ref$2E$2Eis$24__heap$2Eref(Ref$2Enull) && Ref$2Enull == $24__heap$2Eref(Ref$2E$2Etag(Ref$2Enull), Ref$2E$2Eserial(Ref$2Enull), Ref$2E$2Etoken(Ref$2Enull)) && $24__heapAlloc$2E$2Eis$24__heap$2EMkAlloc(a) && a == $24__heap$2EMkAlloc($24__heapAlloc$2E$2Emembers(a)) && $24__heapAlloc$2E$2Eis$24__heap$2EMkAlloc(b) && b == $24__heap$2EMkAlloc($24__heapAlloc$2E$2Emembers(b)) ==> ($24__heap$2EAlloc$2Eallocated(a, p$q0) ==> $24__heap$2EAlloc$2Eallocated(b, p$q0)))) }
function $24__heap$2EAlloc$2EallocatesExactly(a: $24__heapAlloc, b: $24__heapAlloc, r: Ref): bool { ((r != Ref$2Enull) && (!$24__heap$2EAlloc$2Eallocated(a, r))) && (forall p$q0: Ref :: (Ref$2E$2Eis$24__heap$2Eref(p$q0) && p$q0 == $24__heap$2Eref(Ref$2E$2Etag(p$q0), Ref$2E$2Eserial(p$q0), Ref$2E$2Etoken(p$q0)) && Ref$2E$2Eis$24__heap$2Eref(Ref$2Enull) && Ref$2Enull == $24__heap$2Eref(Ref$2E$2Etag(Ref$2Enull), Ref$2E$2Eserial(Ref$2Enull), Ref$2E$2Etoken(Ref$2Enull)) && $24__heapAlloc$2E$2Eis$24__heap$2EMkAlloc(b) && b == $24__heap$2EMkAlloc($24__heapAlloc$2E$2Emembers(b)) && $24__heapAlloc$2E$2Eis$24__heap$2EMkAlloc(a) && a == $24__heap$2EMkAlloc($24__heapAlloc$2E$2Emembers(a)) ==> ($24__heap$2EAlloc$2Eallocated(b, p$q0) == ($24__heap$2EAlloc$2Eallocated(a, p$q0) || (p$q0 == r))))) }
type Field T;
type $24__heapOtherFieldId;
type {:strata_datatype} FieldId;
function FieldId$tag($x: FieldId): int;
function {:strata_constructor} $24__heap$2EotherFieldId($24__heap$2EotherKey: $24__heapOtherFieldId): FieldId;
const {:strata_constructor} $24__heap$2Efield$2EAccount$2Ebalance: FieldId;
function {:strata_tester} FieldId$2E$2Eis$24__heap$2EotherFieldId($x: FieldId): bool;
function {:strata_tester} FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($x: FieldId): bool;
function {:strata_selector} FieldId$2E$2E$24__heap$2EotherKey($x: FieldId): $24__heapOtherFieldId;
axiom FieldId$tag($24__heap$2Efield$2EAccount$2Ebalance) == 1 && !FieldId$2E$2Eis$24__heap$2EotherFieldId($24__heap$2Efield$2EAccount$2Ebalance) && FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($24__heap$2Efield$2EAccount$2Ebalance);
type {:strata_datatype} Locs;
function {:strata_constructor} $24__heap$2EmkFootprint(bits: arrow Ref (arrow FieldId bool)): Locs;
function {:strata_tester} Locs$2E$2Eis$24__heap$2EmkFootprint($x: Locs): bool;
function {:strata_selector} Locs$2E$2Ebits($x: Locs): arrow Ref (arrow FieldId bool);
function Locs$2Emem(L: Locs, o: Ref, k: FieldId): bool { $apply($apply(Locs$2E$2Ebits(L), o), k) }
const Locs$2Enone: Locs;
axiom Locs$2E$2Eis$24__heap$2EmkFootprint($24__heap$2EmkFootprint($lambda1())) && Locs$2E$2Ebits($24__heap$2EmkFootprint($lambda1())) == ($lambda1());
axiom Locs$2Enone == $24__heap$2EmkFootprint($lambda1());
function Locs$2Eat(p: Ref, j: FieldId): Locs { $24__heap$2EmkFootprint($lambda3(p, j)) }
function Locs$2Eobject(p: Ref): Locs { $24__heap$2EmkFootprint($lambda5(p)) }
function Locs$2Eobjs(s: [Ref]bool, j: FieldId): Locs { $24__heap$2EmkFootprint($lambda7(s, j)) }
function Locs$2Eunion(A: Locs, B: Locs): Locs { $24__heap$2EmkFootprint($lambda9(A, B)) }
function Locs$2Esubset(A: Locs, B: Locs): bool { (forall o$q0: Ref :: (Ref$2E$2Eis$24__heap$2Eref(o$q0) && o$q0 == $24__heap$2Eref(Ref$2E$2Etag(o$q0), Ref$2E$2Eserial(o$q0), Ref$2E$2Etoken(o$q0)) ==> (forall k$q1: FieldId :: (0 <= FieldId$tag(k$q1) && FieldId$tag(k$q1) < 2 && (FieldId$2E$2Eis$24__heap$2EotherFieldId(k$q1) <==> FieldId$tag(k$q1) == 0) && (FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance(k$q1) <==> FieldId$tag(k$q1) == 1) && (FieldId$2E$2Eis$24__heap$2EotherFieldId(k$q1) ==> k$q1 == $24__heap$2EotherFieldId(FieldId$2E$2E$24__heap$2EotherKey(k$q1))) && (FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance(k$q1) ==> k$q1 == $24__heap$2Efield$2EAccount$2Ebalance) && Locs$2E$2Eis$24__heap$2EmkFootprint(A) && A == $24__heap$2EmkFootprint(Locs$2E$2Ebits(A)) && Ref$2E$2Eis$24__heap$2Eref(o$q0) && o$q0 == $24__heap$2Eref(Ref$2E$2Etag(o$q0), Ref$2E$2Eserial(o$q0), Ref$2E$2Etoken(o$q0)) && Locs$2E$2Eis$24__heap$2EmkFootprint(B) && B == $24__heap$2EmkFootprint(Locs$2E$2Ebits(B)) ==> (Locs$2Emem(A, o$q0, k$q1) ==> Locs$2Emem(B, o$q0, k$q1)))))) }
function $24__heap$2EAlloc$2Eunallocated(a: $24__heapAlloc): Locs { $24__heap$2EmkFootprint($lambda11(a)) }
function $24__heap$2EAlloc$2EunallocatedAt(a: $24__heapAlloc, j: FieldId): Locs { $24__heap$2EmkFootprint($lambda13(a, j)) }
type $24__heapRest;
type {:strata_datatype} $24__heapRow;
function {:strata_constructor} $24__heap$2EMkRow(at0: int, other: [$24__heapOtherFieldId]$24__heapRest): $24__heapRow;
function {:strata_tester} $24__heapRow$2E$2Eis$24__heap$2EMkRow($x: $24__heapRow): bool;
function {:strata_selector} $24__heapRow$2E$2Eat0($x: $24__heapRow): int;
function {:strata_selector} $24__heapRow$2E$2Eother($x: $24__heapRow): [$24__heapOtherFieldId]$24__heapRest;
type {:strata_datatype} Heap;
function {:strata_constructor} $24__heap$2EMkHeap(alloc: $24__heapAlloc, rows: [Ref]$24__heapRow): Heap;
function {:strata_tester} Heap$2E$2Eis$24__heap$2EMkHeap($x: Heap): bool;
function {:strata_selector} Heap$2E$2Ealloc($x: Heap): $24__heapAlloc;
function {:strata_selector} Heap$2E$2Erows($x: Heap): [Ref]$24__heapRow;
function $24__heap$2Eread$2EAccount$2Ebalance(h: Heap, o: Ref): int { $24__heapRow$2E$2Eat0(Heap$2E$2Erows(h)[o]) }
function $24__heap$2Ewrite$2EAccount$2Ebalance(h: Heap, o: Ref, v: int): Heap { $24__heap$2EMkHeap(Heap$2E$2Ealloc(h), Heap$2E$2Erows(h)[o := $24__heap$2EMkRow(v, $24__heapRow$2E$2Eother(Heap$2E$2Erows(h)[o]))]) }
function Heap$2EonlyModifies(before: Heap, after: Heap, mask: Locs): bool { (Heap$2E$2Erows(before) == Heap$2E$2Erows(after)) || ((forall o$q0: Ref :: { $24__heapRow$2E$2Eat0(Heap$2E$2Erows(after)[o$q0]) } (Ref$2E$2Eis$24__heap$2Eref(o$q0) && o$q0 == $24__heap$2Eref(Ref$2E$2Etag(o$q0), Ref$2E$2Eserial(o$q0), Ref$2E$2Etoken(o$q0)) && Locs$2E$2Eis$24__heap$2EmkFootprint(mask) && mask == $24__heap$2EmkFootprint(Locs$2E$2Ebits(mask)) && 0 <= FieldId$tag($24__heap$2Efield$2EAccount$2Ebalance) && FieldId$tag($24__heap$2Efield$2EAccount$2Ebalance) < 2 && (FieldId$2E$2Eis$24__heap$2EotherFieldId($24__heap$2Efield$2EAccount$2Ebalance) <==> FieldId$tag($24__heap$2Efield$2EAccount$2Ebalance) == 0) && (FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($24__heap$2Efield$2EAccount$2Ebalance) <==> FieldId$tag($24__heap$2Efield$2EAccount$2Ebalance) == 1) && (FieldId$2E$2Eis$24__heap$2EotherFieldId($24__heap$2Efield$2EAccount$2Ebalance) ==> $24__heap$2Efield$2EAccount$2Ebalance == $24__heap$2EotherFieldId(FieldId$2E$2E$24__heap$2EotherKey($24__heap$2Efield$2EAccount$2Ebalance))) && (FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($24__heap$2Efield$2EAccount$2Ebalance) ==> $24__heap$2Efield$2EAccount$2Ebalance == $24__heap$2Efield$2EAccount$2Ebalance) && $24__heapRow$2E$2Eis$24__heap$2EMkRow(Heap$2E$2Erows(before)[o$q0]) && (Heap$2E$2Erows(before)[o$q0]) == $24__heap$2EMkRow($24__heapRow$2E$2Eat0(Heap$2E$2Erows(before)[o$q0]), $24__heapRow$2E$2Eother(Heap$2E$2Erows(before)[o$q0])) && $24__heapRow$2E$2Eis$24__heap$2EMkRow(Heap$2E$2Erows(after)[o$q0]) && (Heap$2E$2Erows(after)[o$q0]) == $24__heap$2EMkRow($24__heapRow$2E$2Eat0(Heap$2E$2Erows(after)[o$q0]), $24__heapRow$2E$2Eother(Heap$2E$2Erows(after)[o$q0])) ==> (Locs$2Emem(mask, o$q0, $24__heap$2Efield$2EAccount$2Ebalance) || ($24__heapRow$2E$2Eat0(Heap$2E$2Erows(before)[o$q0]) == $24__heapRow$2E$2Eat0(Heap$2E$2Erows(after)[o$q0]))))) && (forall o$q0: Ref :: (Ref$2E$2Eis$24__heap$2Eref(o$q0) && o$q0 == $24__heap$2Eref(Ref$2E$2Etag(o$q0), Ref$2E$2Eserial(o$q0), Ref$2E$2Etoken(o$q0)) && $24__heapRow$2E$2Eis$24__heap$2EMkRow(Heap$2E$2Erows(before)[o$q0]) && (Heap$2E$2Erows(before)[o$q0]) == $24__heap$2EMkRow($24__heapRow$2E$2Eat0(Heap$2E$2Erows(before)[o$q0]), $24__heapRow$2E$2Eother(Heap$2E$2Erows(before)[o$q0])) && $24__heapRow$2E$2Eis$24__heap$2EMkRow(Heap$2E$2Erows(after)[o$q0]) && (Heap$2E$2Erows(after)[o$q0]) == $24__heap$2EMkRow($24__heapRow$2E$2Eat0(Heap$2E$2Erows(after)[o$q0]), $24__heapRow$2E$2Eother(Heap$2E$2Erows(after)[o$q0])) ==> (forall k$q1: $24__heapOtherFieldId :: { $24__heapRow$2E$2Eother(Heap$2E$2Erows(after)[o$q0])[k$q1] } (FieldId$tag($24__heap$2EotherFieldId(k$q1)) == 0 && FieldId$2E$2Eis$24__heap$2EotherFieldId($24__heap$2EotherFieldId(k$q1)) && !FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($24__heap$2EotherFieldId(k$q1)) && FieldId$2E$2E$24__heap$2EotherKey($24__heap$2EotherFieldId(k$q1)) == k$q1 && Locs$2E$2Eis$24__heap$2EmkFootprint(mask) && mask == $24__heap$2EmkFootprint(Locs$2E$2Ebits(mask)) && Ref$2E$2Eis$24__heap$2Eref(o$q0) && o$q0 == $24__heap$2Eref(Ref$2E$2Etag(o$q0), Ref$2E$2Eserial(o$q0), Ref$2E$2Etoken(o$q0)) && 0 <= FieldId$tag($24__heap$2EotherFieldId(k$q1)) && FieldId$tag($24__heap$2EotherFieldId(k$q1)) < 2 && (FieldId$2E$2Eis$24__heap$2EotherFieldId($24__heap$2EotherFieldId(k$q1)) <==> FieldId$tag($24__heap$2EotherFieldId(k$q1)) == 0) && (FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($24__heap$2EotherFieldId(k$q1)) <==> FieldId$tag($24__heap$2EotherFieldId(k$q1)) == 1) && (FieldId$2E$2Eis$24__heap$2EotherFieldId($24__heap$2EotherFieldId(k$q1)) ==> ($24__heap$2EotherFieldId(k$q1)) == $24__heap$2EotherFieldId(FieldId$2E$2E$24__heap$2EotherKey($24__heap$2EotherFieldId(k$q1)))) && (FieldId$2E$2Eis$24__heap$2Efield$2EAccount$2Ebalance($24__heap$2EotherFieldId(k$q1)) ==> ($24__heap$2EotherFieldId(k$q1)) == $24__heap$2Efield$2EAccount$2Ebalance) ==> (Locs$2Emem(mask, o$q0, $24__heap$2EotherFieldId(k$q1)) || ($24__heapRow$2E$2Eother(Heap$2E$2Erows(before)[o$q0])[k$q1] == $24__heapRow$2E$2Eother(Heap$2E$2Erows(after)[o$q0])[k$q1]))))))) }
function Heap$2Eallocated(h: Heap, r: Ref): bool { $24__heap$2EAlloc$2Eallocated(Heap$2E$2Ealloc(h), r) }
function Heap$2Egrows(h0: Heap, h1: Heap): bool { $24__heap$2EAlloc$2Egrows(Heap$2E$2Ealloc(h0), Heap$2E$2Ealloc(h1)) }
function Heap$2EallocatesExactly(h0: Heap, h1: Heap, r: Ref): bool { $24__heap$2EAlloc$2EallocatesExactly(Heap$2E$2Ealloc(h0), Heap$2E$2Ealloc(h1), r) }
function Locs$2Eunallocated(h: Heap): Locs { $24__heap$2EAlloc$2Eunallocated(Heap$2E$2Ealloc(h)) }
function Locs$2EunallocatedAt(h: Heap, k: FieldId): Locs { $24__heap$2EAlloc$2EunallocatedAt(Heap$2E$2Ealloc(h), k) }
function $24__heap$2EmarkHeap(h: Heap, r: Ref): Heap { $24__heap$2EMkHeap($24__heap$2EAlloc$2Emark(Heap$2E$2Ealloc(h), r), Heap$2E$2Erows(h)) }
const Account$2Ebalance: Field int;

procedure P()
{
  assert {:label "t"} true;
}
