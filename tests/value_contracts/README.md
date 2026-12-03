# Read-policy contract controls

If a later argument changes a record that an earlier argument captured, what
does the callee read? This Python fixture runs each program under three proposed
contracts for a read-only parameter. The differences matter when deciding which
calling conventions preserve a program's meaning. The instruction names below
belong to the fixture. [Study of values and calling conventions](../../docs/research/value-use-and-call-transport.md)

## Run the checks

Run from the repository root with Python 3.11+ and a Git checkout containing
`cb4c9c6ac` and `e97a869af`. The CLI compares the two literal corpora against
those commits. A shallow checkout may need more history. The report writer
takes a fresh path and refuses to overwrite an earlier run.

```sh
python3 -m unittest discover -s tests -p 'test_value_contracts*.py' -v
reports=$(mktemp -d)
python3 tests/value_contracts/check.py --report "$reports/reads.json"
```

Look for `status` equal to `passed-model-only`. Each `observations` row pairs a
case ID and policy with the actual and expected decision, reason, tagged
observations, ordered writes and final caller state. For a deliberate fault,
`controls[].witness` gives the first case and policy that expose it. The same
fields under `post_model_holdouts` describe the later additions.
`source_revision`, `source_paths` and `sources_committed_and_clean` identify the
checkout and whether the listed files match that revision. [Checker](check.py)

## Follow one call

In `VCREAD-003-later-argument`, the caller's record A starts with an inline
word of 7. `bind` captures the parameter. The later argument writes 9 to A
before `call` enters the callee, which reads the inline word and returns.
External writes are declared fixture effects. The parameter itself grants
read access only. [Literal cases and answers](cases.json)

| Policy | What `bind` captures | What happens in this case |
| --- | --- | --- |
| `snapshot` | A fresh shallow copy of A's inline word and link | The callee reads 7. The caller ends with 9. |
| `place` | A reference to A | The callee reads 9. The caller ends with 9. |
| `stable-shallow` | A reference to A with its inline word and link protected from writes through `return` | The program is rejected with `write-during-stability` before execution. The caller keeps 7. |

The same interval covers a `callback` write inside the callee. Writes marked
`before` precede `bind`, and those marked `after` follow `return`. Rejection
applies to the whole program, so its write and observation lists are empty.

A's link initially points to cell A containing 100. Unrelated record B holds
19 and cell B holds 200. In `VCREAD-004-shared-pointee`, all three policies see
cell A change from 100 to 101. In `VCREAD-005-rebind-link`, the callback
redirects A's link to cell B. The snapshot keeps its link to cell A, the place
read follows the new link, and the shallow stability rule rejects the program.
The protection covers A's inline fields only. `same-place` compares the
parameter's identity with A's and is true for both policies that reference A.

## Post-freeze clarifications

The caller's initial objects live through the result observation.
`escape TARGET result` creates a loan inside the callee, and `read-loan`
observes its target after return. The choice of target determines its lifetime.

| Target | What the loan designates | Rule at return |
| --- | --- | --- |
| `param` | The parameter's inline word | A loan into A survives. The snapshot expires. The `stable-shallow` promise ends at return, so a subsequent write to A is visible. |
| `pointee` | The cell selected by the link at `escape` | The cell survives and the loan keeps its identity across later link changes. |
| `scratch` | A call-local copy of the inline word created and read by `scratch` | Scratch expires at return. |

A `global` destination outlives every available target. The refusal reason for
an expired target is `loan-outlives-origin`. The `snapshot-deep-clones` fault
alters pointee reads only. [Model and instruction validation](model.py)

## Additive post-model controls

After the baseline model at `71209276d`, two additional programs were frozen
at `e97a869af`. `VCREAD-016-same-value-write` tests that writing 7 over 7
still violates shallow stability. `VCREAD-017-captured-pointee-origin` captures
cell A, redirects the link to B after return and writes 101 to A. The returned
loan reads 101 under every policy. [Additional cases](holdouts.json)

## Evidence and scope

| Corpus | Programs | Policy comparisons | Admitted | Rejected | Targeted faults detected |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original, frozen at `cb4c9c6ac` before the model | 15 | 45 | 32 | 13 | 11 |
| Added after the model | 2 | 6 | 5 | 1 | 2 |

Both groups were informed by prior research. The model computes results
independently of the literal answers and either compiler. Keep the answers
fixed and record new cases separately. The checker distinguishes a Boolean
identity result from an integer and treats model crashes as test failures.
The optimized-Python regression deliberately erases observations to catch a
false pass previously caused by disabled assertions. [Regression](../test_value_contracts_cli.py) · [Retained summary](../../docs/research/results/value-contracts/summary.json) · [Review and complete receipts](../../docs/research/read-contract-controls.md)

These results compare finite logical policies. Choosing a language default or
changing argument transport requires evidence from the relevant Surface, Core
and native implementations. General aliasing, inference, atomics and concurrent
access need their own tests. For storage stability, resource settlement or
asynchronous buffer access, use the related controls. [Pinning](pinning/README.md) · [Duties](duties/README.md) · [Owned reads](../operation_contracts/README.md)
