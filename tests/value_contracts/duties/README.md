# Exact resource duties and represented exits

Who must finish a resource after an operation returns an error? This Python
model follows an obligation, called a *duty*, through local bindings, loans
and caller outputs. Each duty belongs to one resource instance. Two resources
can share a protocol type and still require separate terminal actions.

The histories describe a proposed contract using fixture instructions. The
[research guide](../../../docs/research/pinning-and-duty-controls.md) connects
the model to a separately tested [Surface retained-owner
example](../../../surface/tests/transitions/retained/README.md).

## Run the checks

Run from the repository root with the project’s Python 3.11+ environment and Git history containing
`d3f7c7b60` and `3df74314c`. The first command tests the model and checker,
including event ordering and preservation of error code zero under `python -O`.

```sh
python3 -m unittest discover -s tests -p 'test_duty_contracts.py' -v
reports=$(mktemp -d)
python3 tests/value_contracts/duties/check.py --report "$reports/duties.json"
```

Expect four passing tests and a report with `status` set to
`passed-model-only`. The runner verifies both frozen inputs against Git and
writes to a new path. In the JSON, `observations` records each step and
`controls` gives the first mismatch for each deliberately introduced fault.
`post_model_holdouts` contains the results for the later histories. Check
`source_revision` and `sources_committed_and_clean` before citing the run.
The latter covers the listed `source_paths`, including this guide.
[Report runner](check.py) · [Regression tests](../../test_duty_contracts.py)

## Trace a retained error

In `VCDUTY-002-retained-zero`, local binding `a` initially owns instance `A`.
The fixture supplies the outcome of the terminal action. The model decides
whether the action may proceed and tracks who owns the duty afterward.
[Original histories](cases.json)

| Step | Result | Duty for `A` |
| --- | --- | --- |
| Finish `a` with `err-retained`, code `0`, replacement `kept` | Admitted. The error is recorded and `a` is consumed. | Local, under `kept`. |
| Retry using `a` | Refused with `missing-binding`. The event log still has one entry. | Local, under `kept`. |
| Finish `kept` with `ok` | Admitted. A second terminal event is recorded. | Settled. |
| Exit with `err` | Admitted. The scope ends. | Settled. |

The outcome tag determines custody. In `VCDUTY-003-consumed-error`,
`err-consumed` with code `9` settles the duty immediately. In
`VCDUTY-015-return-error-and-namespace`, `return-owner` transfers the duty to
the caller's `out` slot immediately. A local attempt to finish `out` fails
with `missing-binding`, and the caller still owns `A` after `exit err`.
[Additional histories](holdouts.json)

## Read a history

A history starts with zero, one or two local resources. Each step is
`[instruction, admitted, reason, value, shape]`. A refusal sets a reason,
returns `null` and preserves the complete state. An admitted adapter error
records the event and returns its tagged outcome, including the error code.

| Instruction | Rule in the fixture |
| --- | --- |
| `acquire binding instance outcome code` | The slot must be vacant and the instance free of active duties. An admitted `ok` creates a local duty. An admitted `err` records the failed attempt with zero new duties. |
| `terminal binding instance outcome code replacement` | The binding must own the named instance with all its loans ended. Every admitted outcome consumes the binding. `ok` and `err-consumed` settle the duty. `err-retained` requires a replacement slot vacant before the action, while the original slot is still occupied. |
| `move source destination` | Transfer the binding to a vacant slot. Live loans follow the instance. |
| `duplicate source destination` / `dispose binding` | Duplication is refused for these resources. Disposal is refused while a duty is open. |
| `borrow binding loan` / `drop-loan loan` | Start or end one observer of the instance. Dropping a loan preserves the duty. The owner of `B` may settle it while `A` is borrowed. |
| `return-owner binding instance output` | Transfer the exact duty to a vacant caller output after all loans on that instance end. Output names have their own namespace. |
| `exit ok` / `exit err` | Both paths require all local duties settled or transferred and all local loans ended. Later operations are refused with `scope-ended`. |

Look up `shape` in `shapes` using `snapshot_fields` for column order.
`bindings`, `loans` and `outputs` map names to instances. `duties` maps each
instance with an outstanding obligation to `local` or `result:NAME`. These
pairs are sorted by their first field. `events` keeps execution order.
`exited` is `null` until a represented exit succeeds.

## Evidence and scope

The original expectations were frozen before model `26aa69f56`. Independent
review informed the later cases for moving a borrowed binding, returning
the exact instance, and preserving caller custody on an error exit. See the
[recorded summary](../../../docs/research/results/value-contracts/duties/summary.json).

| Input | Freeze | Histories | Checked steps | Faults detected |
| --- | --- | ---: | ---: | ---: |
| [Original](cases.json) | `d3f7c7b60` | 13 | 56 | 14 |
| [Added after model review](holdouts.json) | `3df74314c` | 3 | 13 | 4 |

The [checker](../history_check.py) compares the [model](model.py) against
literal outcomes and states. Malformed fixtures and model crashes fail the
run. Keep new expectations independent of the model and freeze additions
separately so the original results remain reproducible.

Coverage is limited to the named resource histories and represented exits.
Reacquisition, general naming rules, cancellation, process death and remote
completion require separate evidence. For a concrete adapter such as SSH,
establish which errors consume or retain its resource from that adapter's
contract and execution.
