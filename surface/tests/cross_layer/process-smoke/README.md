# Six owned-process smoke controls

This source/data packet is frozen before a smoke driver. It selects six calls
to the known Linux helper, six direct children and two fork descendants. All
actual OS observations are unrun. Twelve fake tests and Jeff's separate portable
prototype keep their own evidence and are not these six cases.

Read [PLAN.md](PLAN.md), [CASES.json](CASES.json) and
[SIGNAL-INITIALIZATION.md](SIGNAL-INITIALIZATION.md) before implementation.
[MANIFEST.json](MANIFEST.json) fixes every child, literal answer, source review
and the explicitly retained earlier plan. No PID value is preselected or learned
as an expected result; identity checks must relate actual owned objects and
kernel observations.

Root reviewed the complete child sources, streams, deadlines and count split.
The prospective isolated runner may set/verify its own subreaper state, retain
read-through non-reaping witnesses and send SIGINT only to its captured own PID.
It must reset SIGCHLD in its own main thread before any thread/child, with the
reviewed CPython/Linux implementation remaining trusted. Neither the helper's
handler check nor this packet independently inspects every signal-action flag.

That source/data review permits private driver authoring only. Exact driver,
interpreter, outer supervision/cleanup and runtime paths still need review and
selection before any child or signal is launched. Keep genuine timeout and
interruption evidence separate from deterministic fake interleavings, PID-reuse
claims, Core/native correctness and the still-unrun A behavior campaign.
