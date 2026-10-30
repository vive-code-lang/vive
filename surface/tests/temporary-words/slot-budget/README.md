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

Jeff supplied the no-extra-slot fallback; Shahzad integrated it after review.
Ignored payloads keep their ordinary output word, while named payloads copy into
an existing destination before the temporary is cleared. A missing destination
now fails an internal invariant instead of silently allocating another slot.
The separate lazy-local experiment explicitly initializes wildcard storage
before dropping it for the call. Both remain opt-in pending the repaired replay
and independent review; the normal CLI stays unchanged.

Use `check.py --expect fixed --lake PATH --core-tools-built-from REV --artifacts DIR`
for the candidate, adding `--lazy-locals` for the separate combination. The
corrected pre-repair run at `ea6d26e3` reproduces the regression with 40 Reference
and 120 native observations. The paired D70/C72 grammar, custody, ABI and source
budget contracts are unchanged; this repair restores their experimental
lowering rather than introducing a new language rule.
