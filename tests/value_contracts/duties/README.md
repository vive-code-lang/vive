# Exact resource duties and represented exits

This prospective S1 protocol model separates a linear binding, its exact
resource instance, scoped observers, explicit terminal actions and an enclosing
caller's returned ownership. It is not Vive grammar or a new default for all
values. The fixture's resources are noncopyable and require protocol settlement;
an ordinary representation destructor is not that protocol's terminal action.

`cases.json` freezes thirteen histories before their model. Each step fixes
admission, reason, exact outcome, complete state and ordered adapter events.
The initial resources A/B have the same protocol type. Knowing that type cannot
justify settling B when the current binding owns A.

| Instruction | Declared fixture contract |
| --- | --- |
| `acquire binding instance outcome code` | Success creates one obligation; error creates none. Both record the adapter event. Error zero is still an error. |
| `terminal binding expected-instance outcome code replacement` | Requires that exact instance and no live loan. Consumes the old binding on every admitted outcome. `ok` and `err-consumed` settle its duty; `err-retained` publishes a fresh replacement binding to the same unsettled instance. |
| `move source destination` | Explicit local binding transfer, without a protocol terminal action or owner duplication. Loan origins designate the instance. |
| `duplicate source destination` | Refused for these noncopyable protocol resources. No all-scalar linearity policy is implied. |
| `dispose binding` | Refused while a terminal protocol duty is open. Representation disposal cannot substitute for settlement. |
| `borrow binding loan` / `drop-loan loan` | Create/end one scoped observer. Ending it neither settles the duty nor destroys the resource. |
| `return-owner binding expected-instance output` | Transfers the exact duty to a declared enclosing-caller result. Requires no local borrower. It does not discharge the obligation. |
| `exit ok-or-err` | Both represented exits require no local duty and no live observer. Returned duties stay with the caller; they are not implicitly finalized. |

An admitted terminal error is distinct from a rejected fixture operation. The
former records its error code, event and declared custody effect. A rejected
operation has no event, no outcome and preserves the complete state. The
fixture records only the represented exit branch, not general error-composition
payloads, native faults, cancellation or eventual cleanup under process death.

Factored states list `bindings, duties, loans, outputs, events, exited` in that
order. Bindings/loans/outputs are sorted name-instance pairs. Duties are sorted
instance-custodian pairs (`local` or `result:NAME`). Events retain execution
order. `exited` is null until an admitted represented exit. A later operation
cannot reactivate an ended scope. Initial input selects zero, one or two local
resources; acquisition histories use fresh instance labels within that history.

These are informed logical controls, not blinded holdouts or an OS/SSH adapter.
The same bookkeeping needs distinct actual contracts for SSH, files, sockets,
transactions, cursors and other RP families. Keep the SSH example and every
profile intact; never infer that an actual close error necessarily consumed or
retained its resource. The selected adapter must establish that outcome.

The original freeze is `d3f7c7b60`. Its finite model matches all 56 checkpoints
and detects fourteen targeted implementation faults. Four regression groups
exercise literals, crashes/malformed fixtures, ordered events and optimized
Python's handling of an erased error-zero observation.

```sh
python3 -m unittest discover -s tests -p 'test_duty_contracts.py' -v
python3 tests/value_contracts/duties/check.py --report /tmp/vive-duties.json
```

Use a new report path. Source provenance and frozen bytes are checked by the
same explicit-failure harness as pinning. Errors are not mutation witnesses.

Post-freeze clarification: `return-owner` transfers custody immediately; that
output remains the enclosing caller's duty on either represented exit. Output
names are in a separate namespace and are never locally callable bindings.
A retained replacement must name a currently vacant local slot, different from
the still-occupied input slot at preflight. Names need not be globally unique
forever. Acquisition preflight rejects occupied local slots or currently active
instance identities before an adapter event; an admitted acquisition error is
different. General naming/reacquisition combinations are not qualified here.

Independent static review accepted the original outcomes but identified missing
live-borrower moves, returned duties on error exits, exact return-instance and
pre-exit output-namespace checks. Freeze those additions separately.

Those three informed post-model histories were frozen at `3df74314c` after
baseline model `26aa69f56`. Their thirteen checkpoints now pass and distinguish
four additional targeted faults. Receipts retain the original 56 and later
13 separately. These are not blinded or original preimplementation cases.
