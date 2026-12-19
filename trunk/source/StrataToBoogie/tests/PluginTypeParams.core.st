program Core;

// A type with parameters becomes `type U a;`; the plugin rejects it.
type U (a : Type);
procedure P() { };
