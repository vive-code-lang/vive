# Private mixed payload adoption

The original private-outcome CASES.json N08 retains its literal appended
`sum Bad { Both(Pair,Count) }` and S_UNSUPPORTED forecast. S-OUTCOME-010 deliberately
admits that closed private declaration. The maintained regression checks its two
logical fields, four-word tag-plus-leaf layout and default API omission instead
of retaining an obsolete rejection. This is explicit compatibility reuse, not a
new blind case or a target-derived numeric oracle.

The public-outcome packet N07 remains rejected S_UNSUPPORTED. Public sole-record
contracts remain admitted. Native record ABI, Result record errors, nested
outcomes, owners/loans/host/generic payloads and scalar record patterns stay outside
this extension. No original CASES or behavior expectation is rewritten.

The new N02 forecast is separately reviewed: constructor arity uses S_ARITY,
while malformed match bindings use the existing S_MATCH category. The
[scalar control](scalar-match-arity.vive), which has no record or new mixed
payload, rejects S_MATCH with “requires 2 payload bindings”. The new mixed
recipe rejects S_MATCH with “requires 3 payload bindings”. The frozen CASES
retains its original S_ARITY prediction; the maintained harness applies this
explicit diagnostic correction. No behavior value or production code is changed.
The first failure and original harness are retained with the run evidence.
