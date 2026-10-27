# Scoped-policy source screen

These `.txt` files are **unimplemented source sketches**, outside the accepted
grammar. `scope h join` would retain one owner through a body, run its selected
terminal operation once, then pass the body outcome and cleanup outcome to the
ordinary typed `join` helper. `yield` would terminate that body, not its enclosing
function. No such syntax, inference or runtime behavior is implemented.

Both sketches intend the existing thirteen-case exit policy: no owner on failed
acquisition, value evaluation before cleanup, both ordinary causes retained
including zero, one finalizer on modeled traps, and unpublished trap outputs.
Any implementation would additionally need independent combiner-trap cases after
consumption, early exits, rejection of unresolved retry owners and full Core
admission. A block is not permission to infer a universal cleanup-error wrapper.

The complete early-yield sketch costs 364 tokens; the single-exit sketch costs
371. The implemented helper control costs 368, and the shorter explicit direct
control costs **329**. Both cl100k and o200k agree. Full policy/helper declarations
are counted. Candidate equivalence, agent error rates and runtime costs remain
unmeasured; source counts alone do not validate a language feature.

**Decision: park these spellings as a token-reduction proposal.** Neither improves
the best current control, so no new keyword or parser production is justified by
this screen. Keep the source and [count record](../../../../docs/spec/results/surface-scope-screen.json)
for a later multi-resource study. Private owner-using helpers with the existing
`edit` spelling are a separate compositional capability to qualify next.
