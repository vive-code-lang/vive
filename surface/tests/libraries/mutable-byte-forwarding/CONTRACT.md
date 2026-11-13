# Static forwarding for mutable byte libraries

Candidate frozen before implementation; no measured savings. Reuse S-MODULE-004:
`pub whole = policy.whole();` and `pub prefix = policy.windowed(first:0);`.
No keyword, callable value, closure, Core operation or ABI change.

Apply the new gate only to the qualified two-module graph with an actual builtin
edit Bytes formal. Keep the current pure-readonly/static-forwarding paths and
all standalone/scalar behavior unchanged. The library remains import-free;
resources, records, host/Words, extra roots/imports and operation units stay out.

A client forwarding declaration selects an actual imported public defined byte
function. Derive unbound names, order, canonical nominal types, result and the
exact Bytes access mode from that target. Copy only view/edit for builtin Bytes;
never infer owner/take/host/Words permissions from a similarly named annotation.
The root must remain unbound. Existing named scalar integer/Bool bindings retain
their duplicate/unknown-name, nominal/domain and literal-only checks.

Original eligibility must inspect complete current group/alias/public/target
facts while the client is still a signature-free placeholder. Recognize valid
Source forwarding separately from a private Core prototype or operation unit.
Do not insert an invented signature or cached approval to pass preflight.
After elaboration, recheck actual complete Linked declaration partitions and
qualifiers even without count loops. No unrelated loop should be required in a
mutable graph; preserve the existing pure-readonly profile's separate rules.

Keep defining-module private helpers/prototypes/domains inaccessible. Use the
same explicit provider and exact mutable binding delegate. Synthesized calls
retain existing physical readonly adapters/helper frames for every downgrade,
including bare roots and nullary Err; readonly-to-edit remains refused.

Likely code sites: count_iteration._byte_modules target-mode predicate,
byte_calls.preflight's forwarding/Core-prototype distinctions, and
modules.Graph.link.resolve's exact qualified access copying. No lowerer or Core
change is expected; do not relax cached-interface authority or alias checks.

Before code freeze exact APIs against explicit wrappers, scalar-prefix cases,
private/missing targets, bound Bytes, invalid scalar bindings, deferred mode/graph
neighbors and dirty original/Linked facts. Reuse the twelve qualified reborrow
rows plus empty controls explicitly; new prefix observations need their own
freeze. Compare wrapper source with unchanged library/provider and fair Core
adapters, then complete retrieval/repair costs. No whole-agent2x claim follows.
