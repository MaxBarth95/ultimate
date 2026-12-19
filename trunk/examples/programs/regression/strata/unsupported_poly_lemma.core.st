//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: polymorphic lemma `idEq`
program Core;

// Type parameters are written as Boogie type parameters; the plugin rejects them.
function id<T>(x : T) : T { x }

lemma [idEq]<T>: forall x : T :: id(x) == x;
