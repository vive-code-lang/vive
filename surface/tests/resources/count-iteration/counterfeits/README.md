# Informed wrong-program controls

These inputs were authored after implementation and before their executions.
They test whether the qualification detects two specific admitted wrong programs;
they neither amend the original 75 histories / 45 refusals nor establish general
mutation coverage. Execution was unrun at the freeze. The later committed replay
now passes at Source `dc9c4635f` / actual Core `a60355743`.

| Control | Correct outcome | Required wrong outcome |
| --- | --- | --- |
| [Source break policy](source-break/control.json), input `[3,3,0]` | `Ok(2)`, two reads, one close | `Ok(5)`, the same two reads and one close |
| [Core latch stride](core-latch/control.json), input `[2,0,0]` | `Ok(5)`, two reads, one close | `Ok(2)`, one read and one close |

The Source change adds the already-read value before the existing break. Its
literal frozen row and complete Source copy are retained. The Core change advances
the induction slot by two instead of one, preserving the range guard and owner
operations. Its separate success-provider row is informed; the original row with
those input words had a close refusal that concealed the sum.

Reuse only the selected sealed primary at Source `df1622d50` / actual Core build
`a60355743`, with its complete provider closure and real-file observer. Bind fresh
Source emissions and checked APIs for the Source change; admit and snapshot both
the reused Core baseline and its exact one-instruction mutant. The actual shared
procedure has the `private ` prefix before the header recorded in the
[strict anchors](core-latch/anchors.json). Match that complete line deliberately.
If the product or mapping differs, stop for a new binding review.

Both Source call styles and the shared Core baseline/mutant need actual Reference
and native observations. A crash, refusal, Fault, arbitrary mismatch or skipped
stage is not a detected counterfeit. Require the exact literal wrong observation
and rejection by the correct observation, including caller places, events,
counters and physical-file identity. Keep Source checks, Core admission, ABI,
import-only Reference projections and last-consumer retirement explicit.

`../counterfeit_runtime.py` implements the separate 64-actor replay. Its required
flags bind the fixture freeze, producer revision, reviewed intake helper revision,
actual Core build and unchanged sealed primary; use `--help` for the interface.
The planned four Reference / 12 native observations use 12 new C builds, two
fresh Source emissions, three nativeC translations and one reused baseline C
product. Pure harness tests are not executions of these clients.

The completed replay passes all 64 actors: four Reference and 12 native
observations, including 12 exact wrong-success streams rejected by the original
oracle and four correct baseline streams. All 12 binaries are retired.
[Summary and immutable raw evidence](../../../../../docs/research/results/surface-count-resource/counterfeit-summary.json)

The first committed attempt at `98831c906` stopped before any actor because its
input list also bound this subsequently updated instruction page to the earlier
freeze. The replay now binds only the six actual Source/JSON inputs to `e8fef1f15`;
their bytes and answers are unchanged. Preserve that zero-actor failure separately.

The [immediate payload-guard assertion](../first_guard.py) is a separate structural
check of retained products. Neither it nor these two controls proves arbitrary
translation correctness, cleanup, general resources, speed, size or agent costs.
