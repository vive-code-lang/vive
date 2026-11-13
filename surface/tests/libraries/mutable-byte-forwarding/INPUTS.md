# Independent mutable byte forwarding inputs

The static and explicit clients use the same module and public entry names.
The library and provider are exact unchanged copies of the mutable-module
freeze. The six existing API literals remain byte-identical, including canonical
`byte_reborrow` domains/outcomes and edit access. They derive from actual imported
public defined functions, not invented placeholder signatures.

`seeded = policy.whole(a:5)` binds only one scalar literal. Its incoming root and
unbound `b:byte_reborrow.Value` keep target order and identity. The explicit
control passes `5` through an ordinary wrapper. Its one behavior row explicitly
reuses R01: the same input bytes, remaining `b=7`, Ok507 and final bytes, with
`a=5` moved to the declaration. This is not a new holdout or algorithm.

The twelve original reborrow rows and native null-empty control are reused
unchanged and separately labeled. Existing handwritten Core controls remain the
baseline; no new numerical Core code is introduced. Builtin Result is Ok0/Err1;
named First keeps Err0/Ok1. Both clients are count-free.

Twelve rejection recipes cover private/missing targets and prototypes, a bound
root, unknown/duplicate/scalar-invalid bindings, excluded graph members and take
mode. Raw profile, provider and complete original/Linked authority controls retain
their prior boundaries. Static declarations do not grant body-editor access.

Source/compiler/runtime tools are unrun at input freeze. Later tool histories,
provider refresh, runtime and full library/provider cost accounting remain
separate. No source-only saving is a whole-agent token-efficiency result.
