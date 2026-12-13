# Re-export checked windows

Clients can pass their own bounds to `read_window`. Calling `read_one` selects the first element of the two-word window starting at index 1. See [the client](forward.vive).

```vive
pub import "../helpers/window.vive" (Read, read_window)

pub fn read_one(xs:span):Read => read_window(xs, 1, 3, 0)?
```

Run `python3 -m unittest surface.tests.component.test_word_span_window_forwarding` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

The selected API retains the exact unbound `view input:Words` root. Unbound
`read_window` inherits the target's scalar order and canonical contracts.
Exactly two normal modules participate through one client import and an
import-free library. Eligibility comes from the actual current direct public
ordinarily defined target before the alias has a generated signature. Complete
original/current Linked authority, inferred signature, retained declaration,
generated target and actuals remain checked. Chains, prototype/operation targets,
root binding, extra edges/count loops, stored or escaping views and mixed
Bytes/host/resource graphs remain excluded.

Window lowering is unchanged. Geometry precedes later arguments; children open
after them, use parent-relative coordinates, restore the parent and release on
ordinary success/trap. Encoded Err0 remains an ordinary outcome. Reachable helper
windows still select real shared frames for inline requests. Existing scalar,
Bytes, nominal Words and whole-root contracts remain.

Independent input/API/Source/adoption freeze is `cb98cf706`, before the two-file
admission change. [Exact adoptions](ADOPTION.json) retain the old module F13 and
unused-window R10 Sources byte-for-byte as new positives. Their original packets
and original refusal evidence remain unchanged. The nine module histories,
provider-window/whole-root/provider-free controls and bound read projection reuse
11 exact earlier helper rows as 13 tapes. No new numerical answer/holdout or Core
baseline is added.

| Actual alias/explicit × requested inline/shared | Reference | Native GCC O0/O3 |
| --- | ---: | ---: |
| 13 reused/projected tapes | 52 | 104 |

The run holds `cb98cf706` plus its captured four-file compiler snapshot (two files
changed); it is not clean-commit runtime provenance. Generated Core, maps, C,
authored C ABI headers and native backing/output observers are retained. All
commands exit0 on the first runtime attempt. All80 owned ELF executables were
retired: 1,300,112 logical bytes. No Rust outputs were produced; existing shared
Lean tools/cache remain in use. Native C/compiler/OS and Source graph construction
remain trusted; this is no general native/Fault theorem.

Source checks pass40 methods in normal/-O Python (33 prior plus7 new),48 further
adjacent methods and81 unit methods normally. Component discovery exposes the
new packet's seven methods. The first old-harness attempt exits1 at the deliberate
F13/R10 adoption points (three obsolete assertions, one resulting harness error);
the new positive harness is separate. A child combined invocation also exits1
because literal `discover` was passed as a module; corrected normal/-O reports
exit0. Original reports remain separate from passing results. There was no
runtime failure or compiler defect found in this slice.

```sh
python3 -m unittest surface.tests.component.test_word_span_window_forwarding -v
python3 surface/tests/libraries/word-spans/window-forwarding/runtime.py \
  /tmp/vive-word-window-alias-replay --head "$(git rev-parse HEAD)"
```

The runtime requires prebuilt `core/.lake/build/bin/{vive,nativeC,declarations}`,
the pinned Core Lake path and a C compiler. It captures identities and refuses
HEAD, compiler or frozen-input changes during the run. Paired D144/C155 records
S-MODULE-009 and unchanged Core operations, ABI and reviewed lock. [Normal public tools](tools/README.md) pass five histories/21 CLI calls on their
first attempt, including ten exact APIs and expected static/stale editor refusals.
Nineteen real declaration-host requests exit0 with the binary unchanged and no
target replay; the inactive held copy was retired (37,832,840 logical bytes).
[Durable evidence](EVIDENCE.md) restores 1,167 exact members with fresh-download
byte/mode/digest verification and optimized saved inspection; no target reruns. Whole-
agent minimum2x, general views/resources/concurrency and deployment parity remain
open.
