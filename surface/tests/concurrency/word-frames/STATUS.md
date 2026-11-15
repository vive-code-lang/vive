# Two-stage span frame: finite Core gate

At `e84ff5d61`, the frozen `bb0961198` Core fixture passes seven Reference and
eight pointer-native observations, including actual EAGAIN. Three static mutations
refuse. Actual runner/supervisor exits are 0; twelve target commands exit 0 and
three deliberate admission refusals exit 1. [Qualification](QUALIFIED.json).

Two readonly children overlap the same incoming word span. An ordinary call makes
them distinct incoming formals for the parallel dispatcher, preserving existing
local-span mobility and duplicate-actual restrictions. Native whole backing and
four canaries stay unchanged. Pthread phases observe joined work versus refused
launch separately. Reference observes public words and held0; word backing poststate
is UNOBSERVED. Only selected cleanup executes; declared open-failure/dispatch-error
continuations and runtime drop/free counts remain unobserved.

The first receiver failed on diagnostic priority before Reference/native: all
three mutations already refused, but borrowed-parameter retention diagnosed parent
dropping first. The corrected check preserves that actual boundary; it does not
claim an independently tested held-child error. Original failed receipt retained.

Diagnostic codes 3/1/2/0/255 are this Core experiment's policy. No Source Words task
permission or general task error mapping is added. No value SDK, Core rule/ABI
change, native theorem or performance/token claim. One owned ELF retired after
consumers; no Rust outputs. [Verified raw evidence](../../../../docs/research/results/core-span-worker-frame-linux.json)
retains both receiver attempts and the corrected offline inspection; restore with
`python3 scripts/artifacts.py restore core-span-worker-frame-linux --from release`. Future Source lowering needs its
own independent cases, all five joined outcomes and existing compiler budgets.
