//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: string literal (strings are not supported)
//#Result: unsupported: operation `Re.Star` (regular expressions are not supported)
program Core;

// Strings and regular expressions (step 12): the types are marked uninterpreted types, the
// operators marked uninterpreted functions, the literals marked constants that list their
// elements exactly (a quote, a backslash and a newline here). The plugin rejects them.
procedure P(s : string) {
  var t : string := str.concat(s, "a\"b\\c\n");
  assert [len]: int.ge(str.len(t), 5);
  assert [re]: str.in.re("ab", re.*(str.to.re("ab")));
};
