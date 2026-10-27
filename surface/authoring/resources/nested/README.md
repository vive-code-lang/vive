# Two-owner authoring control

`core.vive` is a handwritten Core client for the frozen
[42-case resource contract](../../../tests/resources/nested/README.md). It was
written from the observable contract and literal cases, not transformed from
Surface's emitted Core. The shared provider and independent file observer are
unchanged. Qualification must precede a source-cost comparison.

The client checks the same input and provider bounds, reads the outer owner
while the inner owner is live, consumes the inner owner first, and preserves
operation, outer-close and inner-close causes in their original report slots.
An ordinary failure containing zero stays a failure. Modeled traps publish no
result and finalize every still-live owner, ignoring ordinary cleanup results.
A consumed owner is never finalized again after a returned-payload guard fails.

This control merges equivalent flow branches and omits the Surface fixture's
statically false loop. That is allowed in a behavior comparison; reproducing
unnecessary syntax would inflate the Core denominator. Source comparisons must
also show a minimized Surface treatment before crediting those simplifications
as a language advantage. Neither treatment establishes general equivalence or
a held-out authoring result.

During initial admission, the handwritten client needed three source repairs:
the empty exit spelling, retained input words on both exits, and deferring output
publication until all trapping guards had passed. These attempts are not hidden
whole-agent savings; this study does not measure agent repair cost. The final
source admits through Core's checker. Reference and native execution results
will be recorded separately at their actual source and tool revisions.
