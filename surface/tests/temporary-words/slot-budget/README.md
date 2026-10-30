# Ignored payloads must not shrink the source budget

Core's independent review of output-only candidate `5dcdcdfe` reported an
admission regression: 32 sequential acquisition/close matches fit in the normal
emitter's 256-slot budget but both temporary strategies reject them with `S_LIMIT`.
Local reproduction at `d49f9eaa` confirms 225 ordinary locals, actual Core
admission and C export, followed by the temporary emitter's slot-budget refusal.
The normal switch remains unselected.

The discarded `Err(_)` payload still needs a domain check. Giving every ignored
payload an extra persistent snapshot shrinks the admitted program set. The
frozen template, boundary counts and literal outcomes here precede a repair.
The second provider consumes its scalar input on refusal and must remain rejected
with `S_LIBRARY`: acquisition projections already require retained scalar inputs.
The first receiver incorrectly treated that provider as admitted; its failed run
is not qualification. The corrected receiver preserves it as a refusal control
without changing literal behavior expectations. Existing word-call tests cover
consumed scalar snapshots separately.

A repaired emitter must admit the same 31/32/36-site sources without additional
slots, and must keep rejecting 37 sites rather than silently raising the budget.
Check both strategies, the admitted and refused providers, valid zero/refusal/success and invalid
provider/input values through actual Core, Reference and native O0/O2/sanitizers.
Keep output sentinels unchanged on traps. Retain the original resource/owner
histories and Core's independent older-owner case separately; this pure fixture
is not a physical cleanup or general resource proof.

Jeff is investigating the no-extra-slot repair; Shahzad owns this regression
receiver. Coordinate before editing `surface/compiler/frontend.py` so the
candidate under independent review remains identifiable. Any change to the
internal vacancy invariant must be written down; Core permits an unused scalar
local to remain live at return, but input and owner obligations still apply.
