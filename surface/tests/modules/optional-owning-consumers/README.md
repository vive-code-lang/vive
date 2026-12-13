# Receiving an optional ticket

The [ticket example](../private-envelope-returns/receive.vive) checks
the increment of an unsigned byte before or after selecting the arm.
If it refuses before the match, the helper must settle the whole
delivery. After selection only `Granted` owns a ticket.

```sh
python3 -m unittest surface.tests.component.test_optional_owning_consumers
python3 -m surface.tests.envelope_cases
```

Both the local and imported policies run all fourteen original
[observations](CASES.json) in Reference. The imported policy publishes
the sealed variant and its operations while keeping the ticket private.
The two `_bad` entries check 256 as the denial number before storing
the selected variant. The native replay checks the local entries with
both publication layouts, including the untouched output on refusal.

## Earlier qualification

The earlier bounds and interface are preserved below with the
[original sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/optional-owning-consumers).

The bounded shape admits empty/scalar-only arms only when some alternative owns
one finalized ordinary resource. Every arm retains at most two direct fields and
one owner; exact checked storage mapping, explicit one take, scalar extras/output,
public closure and finalizer authority remain required. Entirely scalar outcomes
stay copyable; a potentially owning envelope stays linear even when its runtime
arm is Empty. Existing storage/matching and native owning-entry restrictions stay.

The independent private and explicit public-facade baselines passed control
admission and intended candidate refusals before this implementation. The frozen
packet and existing Delivery provider are unchanged. The bounded implementation
and 20-method focused admission suite pass. The [runtime receiver](check.py)
qualifies at `87b71c89ce6cbc30378c0c775efcf783241b3a2e`, using tools declared from
`67ae26ef9c63bef2c5627d35f11a9030bbe9e96f`: 112 Reference and 224 native O0/O2
observations across 32 private/public, control/candidate, placement/refinement and
call-mode cells. All 206 commands have expected statuses (198 zero, eight native
owning-entry S_ENTRY refusals with wrapper exit 2); process and supervisor exit 0.

The 14 contexts reuse four original inputs plus additive no-owner traps and a
narrow-domain control. Repetitions are not new independent histories. Reference
observes both Result words and held0; native observes both words, raw 0xfeed
sentinels and canaries. Native finalizer/free counts and OS/file effects remain
unobserved. All 64 owned libraries were closed and retired, recovering 1,048,576
allocated bytes. These finite results establish no native theorem, exact-once
finalizer/OS guarantee, whole-agent cost or performance improvement.

[Verified runtime evidence](../../../../docs/research/results/optional-owning-consumers-linux-20261117.json) retains the original baselines and target receipts. The separate full Surface
regression passes 2,843 methods at `87b71c89c` (exit 0); its raw receipts are outside
this runtime asset: [full receipts](../../../../docs/research/results/optional-owning-consumers-full-linux-20261117.json).
