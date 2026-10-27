# Contextual constructor and lexical-name regression

Jeff/DefraLens found a source-resolution defect in public `4eb49d5c`: an imported
scalar helper named `Ok` or `Err` could bind to a same-named root helper. Jeff's
laptop confirmed the wrong emitted path. These sources and literal outcomes are
frozen before the repair, not derived from the compiler's observations.

Both roots must have the same outputs, with and without unrelated root helpers.
Scalar helper calls, inferred scalar locals, domain conversions, typed outcome
locals/assignments, private outcome-input inference and explicit qualified calls
retain their own meaning. A determined Result context chooses its constructor;
inside its scalar payload, the same spelling resolves lexically again. A missing
local helper must not capture a root function, and a qualified scalar helper does
not turn into a Result constructor. Run both lowering strategies and actual
Reference/native outputs; emitted text inspection alone is insufficient.

The repair in `892d0d9e` passes [the retained full-flow replay](../../../../docs/spec/results/surface-module-lexical.json)
at source `faaeaf2e`, using Core tools built from `9a2dd5ea`. Each compiler runs
240 Reference and 720 native observations across both roots and strategies,
with O0/O2 and ASan/UBSan. Two source refusals and an admitted wrong-private-helper
mutation remain independent controls. All 240 sanitizer case-run stderr files
per compiler are empty; compiler/export streams are separate. These are finite
regressions, not a general native-correctness proof.
