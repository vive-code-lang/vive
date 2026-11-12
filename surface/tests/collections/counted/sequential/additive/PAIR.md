# Post-freeze same-module family discriminator

`pair.vive` declares public Left and Right in the same module, using the same
existing vector[word] provider but separate checked private discard_left and
discard_right finalizers. Each has a public retained-edit count helper.
`source-pair.vive` completes/drains/consumes Left before acquiring Right;
only scalar inputs/results cross its public entry. This positive prevents
conflating module-group cardinality with canonical resource-family cardinality.

One added Source-only test checks both distinct canonical identities, the
finalizer association, edit modes, closed provider selection and scalar API.
Its negative changes only `Right using discard_right` to `Right using discard_left`
and requires S_RESOURCE, matching the existing independent
`collections/direct/holdouts.json` wrong-resource-finalizer contract.
Equal Core buffer representation never grants Source nominal equivalence.

This is a later additive discriminator, not one of the two frozen positives or
seven runtime histories. AST parsing passed; compiler/tests/runtime execution
is UNRUN by this author. No broader resource, provider or lifetime guarantee is
claimed. Root owns integration and execution.
