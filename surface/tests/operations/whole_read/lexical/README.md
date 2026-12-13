# Finish a read with an outstanding acknowledgement

The [typed client](finish.vive.in) takes an operation and two receipts anchored
to the same slot. The private `finish_read` binds `notice: target` when it
checks the target, then `notice: ack` when it checks the acknowledgement.
Each `if try invoke` gives the next handler exactly the resources still live
on that path.

| Condition | Handler | Resources besides the borrowed slot |
| --- | --- | --- |
| Stale target | `on_pending` | Pending operation and unused acknowledgement |
| Stale acknowledgement | `on_late` | Returned buffer and outstanding acknowledgement duty |
| Both match, generation available | `on_ready` | Returned buffer and next permit |
| Both match, generation exhausted | `on_retired` | Returned buffer |

`invoke on_ready(..)?` binds the caller's places by name. A change in the
order of the provider's word outputs preserves their meanings. A positional
call with the old order can still type-check and return the wrong words.
If a handler retains the buffer on refusal, the caller must settle that duty
before it can return an error. See the [edited cases](source/edits/cases.json).

## Replay

Build the [Core tools](../../../../../core/README.md) and put their Lean
toolchain on `PATH`. From the repository root, choose a new output directory.

```sh
python3 -m unittest surface.tests.component.test_operation_lexical_source
python3 surface/tests/operations/whole_read/lexical/check.py --artifacts /tmp/read-histories
```

The runner places the public probe beside its private client and imports the
[scripted provider](../../../../../core/bench/resource/read-continuations/README.md).
It checks the [fixed-zero Core control](direct/finish.vive), the client,
[refusals and wrong-result controls](cases.json), and provider edits against
the same [40 recorded histories](../../../../../docs/research/results/core-read-continuations-replayed.json).
It saves the live inputs observed at each Reference handler, the native host's
results and allocation counts, and the baseline Lean custody report.
`CC` and `CFLAGS` select the host compiler and flags. The provider simulates
receipts and allocation denial. This test does not exercise a physical device.

## Earlier source experiments

The [pre-1.0 admission record](ADMISSION.md) and
[original runner and instructions](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/whole_read/lexical)
describe the two retired source forms. The saved map readers use those frozen
texts and their independent [boundary](source/boundary.json).
