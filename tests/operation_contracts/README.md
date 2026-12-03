# Independent operation-contract fixtures

When a caller cancels an asynchronous read, when may it write the buffer again,
and when may it reuse the request slot? The `owned-read-correlated-1` fixture
tests both decisions with one buffer, one slot and one adapter. It also tracks
who must finish the read if the caller stops waiting. The events are inputs to
a Python model of a proposed contract. [Contract and research rationale](../../docs/research/operation-contracts.md)

## Run the checks

From the repository root, use Python 3.11+ and Git. The checker uses assertions,
so run Python with assertions enabled. `-E` ignores any `PYTHONOPTIMIZE`
setting. The report writer replaces an existing file, so give it a fresh path.

```sh
python3 -E -m unittest discover -s tests -p 'test_operation_contracts.py' -v
reports=$(mktemp -d)
python3 -E tests/operation_contracts/check.py --report "$reports/operation.json"
```

A successful report has `status` set to `passed-model-only`. To diagnose a
policy difference, open `controls` and find the relevant mutation. Its
`witness` gives the history ID, zero-based event index, actual result and
expected result at the first divergence. Use the same ID and index in
`observations` to inspect the ordinary run. `tracked_sources_clean` describes
tracked changes across the checkout at `source_revision`. [Replay and report writer](check.py)

## Follow the two receipt orders

Both histories start with `queue`, `submit` and `cancel`. Submission grants
device access to the buffer. Cancellation adds an outstanding acknowledgement.
A receipt must match the adapter origin, slot, generation and kind. The target
receipt must also say that device access has ended (`quiescent`).

| First matching receipt | Who can write the buffer? | When can the slot be recycled? |
| --- | --- | --- |
| Cancellation acknowledgement in `ack-first-retains-backing` | The device still holds access. The model refuses a caller write of 77, accepts a device write of 23, then returns 23 on target completion. | After the target receipt. |
| Target completion in `target-first-retains-identity` | The caller receives 23 and can immediately write 77. | After the late acknowledgement. Until then, both `recycle` and `queue` are refused. |

The acknowledgement needs the original request identity even if the caller
already has the buffer. Recycling advances the generation, and the model
retires the slot at generation `2^63 − 1`. In `shutdown-unresolved-prefix`, a
deadline leaves device access active and the caller responsible for completion.
The separate `explicit-supervisor-drain` history transfers that responsibility
to `supervisor-A` before the caller exits. [Literal histories](histories.json)

## Read an event

Each history fixes the initial state and the arguments of every event. At each
step, `expected` gives `accepted`, a notice, a named state shape, the generation,
buffer value and number of returns. Expand the name under `shapes` to see the
pending receipts, access rights and custodian. A refused event preserves the
entire state. `accepted` describes the transition itself. For example, an
accepted `submit_refuse` records the adapter declining submission and returns
the queued buffer to its owner.

## Evidence and scope

The literal histories were frozen at `b18e297d` before the independent model
at `5309173c`. The retained run matches 93 checkpoints across 13 histories and
gives a counterexample for each of ten deliberately faulty policies. The model
computes transitions independently of the expected shapes. Preserve those
expectations when testing another implementation. [Model](model.py) · [Retained report](../../docs/research/results/operation-contracts-model.json)

Receipt authenticity and device quiescence are model inputs. A real adapter
must establish both and observe when memory access ends. Eventual completion
and bounded shutdown also require evidence beyond finite histories. For checked
compiler behavior, follow the Core fixture with its own generation range and
the Surface integration study. [Core owned read](../../core/bench/resource/owned-read/README.md) · [Surface boundary](../../docs/research/operation-source-boundary.md)
