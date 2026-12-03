# Place stability and moving handles

A handle names an object, and the object occupies a storage place. In this
Python model, moving the handle changes which local slot names the object.
Relocating the object changes its place. A *pin* keeps the object at its
current place. A shared *loan* also protects its word from writes.

These histories test a proposed contract with logical places such as `p0`.
Use the [Core specification](../../../core/spec/SPEC.md) for implemented
owner-slot rules and the [duty model](../duties/README.md) for obligations
that survive the end of a loan.

## Run the checks

Run from the repository root with the project’s Python 3.11+ environment and Git history containing
`7cbbb0caf` and `b25405cec`. The first command tests the model and checker,
including detection of an erased observation under `python -O`.

```sh
python3 -m unittest discover -s tests -p 'test_pinning_contracts.py' -v
reports=$(mktemp -d)
python3 tests/value_contracts/pinning/check.py --report "$reports/pinning.json"
```

Expect four passing tests and a report with `status` set to
`passed-model-only`. The runner verifies both frozen inputs against Git and
writes to a new path. In the JSON, `observations` records each step and
`controls` gives the first mismatch for each deliberately introduced fault.
`post_model_holdouts` contains the results for the later histories. Check
`source_revision` and `sources_committed_and_clean` before citing the run.
The latter covers the listed `source_paths`, including this guide.
[Report runner](check.py) · [Regression tests](../../test_pinning_contracts.py)

## Trace a handle transfer and a relocation

In `VCPIN-001-handle-and-place`, handle `a` names object `A` at place `p0`.
A loan observes the triple `[object, place, word]`. Follow the two observations
in the [original history](cases.json).

| Instructions | Handle | Observation |
| --- | --- | --- |
| Pin `A` with token `P`, move the handle from `a` to `c`, then borrow through `c` using `P`. | `c` | `["A", "p0", 7]` |
| End the loan, release `P`, relocate `A` to `p2`, then borrow through `c` again. | `c` | `["A", "p2", 7]` |

A loan captured *before* a handle transfer can still observe its object.
`VCPIN-013-borrowed-handle-transfer` borrows through `a`, transfers the
handle to `c` and observes `["A", "p0", 7]` through the original loan.
[Additional histories](holdouts.json)

## Read a history

Each history starts with handle `a` for `A` at `p0` and optionally `b` for
`B` at `p1`. Both words start at `7`. In `VCPIN-006-exact-pin-origin`,
a loan of `A` using `B`'s pin is refused with `pin-origin` even though the
words match.

| Instruction | Rule in the fixture |
| --- | --- |
| `move-handle source target` | Transfer the handle to a vacant slot. Pins and loans keep their object and place. |
| `pin handle token` / `unpin token` | Pin the object's current place. Release the token once every loan naming that token has ended. |
| `borrow handle loan token` | Capture the object's identity and place. A named token must pin that object there. A `null` token gives the loan an independent lifetime. |
| `observe loan` / `drop-loan loan` | Read the captured object, place and current word, or end that single loan. |
| `write handle word` | A pin alone permits writes. A live loan on the object prevents them. |
| `relocate handle place` / `drop handle` | Release all pins and loans on the object before moving or destroying its storage. Relocation also requires a vacant place. |

A step is `[instruction, admitted, reason, value, shape]`. A refusal sets a
reason, returns `null` and preserves the complete state. Look up `shape`
in `shapes` using `snapshot_fields` for column order. Each column contains
rows sorted by their first field.

| Column | Row |
| --- | --- |
| `handles` | `[slot, object]` |
| `storage` | `[object, place, word]` |
| `pins` | `[token, object, place]` |
| `loans` | `[loan, object, place, token]`, with `null` for an independent loan |

## Evidence and scope

The original expectations were frozen before model `e1a46765e`. Independent
review informed the later cases for transferring a borrowed handle, preventing
destruction while an independent loan is live and releasing a pin while an independent loan
stays live. See the [recorded summary](../../../docs/research/results/value-contracts/pinning/summary.json)
and [research guide](../../../docs/research/pinning-and-duty-controls.md).

| Input | Freeze | Histories | Checked steps | Faults detected |
| --- | --- | ---: | ---: | ---: |
| [Original](cases.json) | `7cbbb0caf` | 12 | 78 | 11 |
| [Added after model review](holdouts.json) | `b25405cec` | 3 | 19 | 3 |

The [checker](../history_check.py) compares the [model](model.py) against
literal outcomes and states. Malformed fixtures and model crashes fail the
run. Keep new expectations independent of the model and freeze additions
separately so the original results remain reproducible.

The observations establish what happens to named places in these finite
histories. Multiple pins on one object, arbitrary aliases, concurrent access
and physical addresses in native code require separate evidence.
