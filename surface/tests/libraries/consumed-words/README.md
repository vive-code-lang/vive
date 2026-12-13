# Consuming a scalar copy

[The client](../writeback/observe.vive) passes a copy for each scalar
argument. The component test imports each of [ok](ok.vive), [err](err.vive)
and [both](both.vive) in turn. Its [32 fixed cases](../writeback/cases.json)
include two arguments copied from the same value.

Run `python3 -m unittest surface.tests.component.test_library_calls` from
the repository root. See [checked calls](../README.md) for a command-line example.

## Original study

The following receipts and commands apply to the earlier prototype interface.

Ordinary word-only Core bindings can now consume an argument on either ordinary
exit. Surface passes a distinct copy for each argument occurrence, so the caller
keeps its value even when the same binding appears twice. Returned payloads still
need their own unambiguous slots or explicit singleton domains, with all existing
guards. Owner and transition bindings retain their stricter scalar-input rules.

The change is admission-only: the existing emitter already restores vacant
temporaries before checking returned payloads. Core instructions, caller-slot
semantics, public exports and foreign authority are unchanged.

## Independent qualification

The [protocol](PROTOCOL.md) and providers were frozen at `a1f42e43`, before
implementation `baadeeb7`. The original 32-case writeback source and literal
oracle are unchanged. Three providers consume on success, refusal or both;
both inline and shared Surface call strategies execute each case.

At `ba67a0ba`, with coherent Core tools built at `8b75c70c`, **each** of Clang
and GCC passes:

| Check | Observations |
| --- | ---: |
| Consumed arguments, Reference | 192 |
| Consumed arguments, native O0/O2/ASan+UBSan | 576 |
| Separate explicit Core `val` control, Reference/native | 4 / 12 |
| Admitted wrong-code controls | 4 |
| Illegal writable-alias refusals | 2 |

The wrong-code controls bypass the argument copy or remove payload guards.
Reference and native execution both expose the independently specified wrong
values. All 19 sanitizer execution logs per compiler are empty. The native
observer also checks that every output sentinel remains unchanged on a trap.
Ordinary payload errors, invalid inputs, repeated arguments and nested-helper
overflow remain distinct cases.

After the worker-planning refactor, a [separate reconciliation](../../../../docs/spec/results/surface-consumed-words-reconciled.json)
at `c6ddbb13`, using coherent tools built at `08a55ff9`, repeats the complete
matrix and controls under both compilers. Every original normal observation
matches, including the explicit-val control. This adds current compatibility
evidence; it does not replace the first execution's source/tool pins.

After Core's D39 cursor changes, the [D40 replay](../../../../docs/spec/results/surface-consumed-words-current.json)
at `adc29464` repeats the entire matrix and controls again with coherent tools
at the same revision. The original observations still match. An earlier launch
stopped at the source-identity preflight because the Core spec changed after the
build pin; no behavior cases ran in that launch. A cached build at the actual
D40 source aligned the pin before the qualified run.

The [final integration replay](../../../../docs/spec/results/surface-consumed-words-head.json)
at `63942e63` repeats the same complete matrix and controls after the shared
identifier, lazy key-template, Reference cursor and host-range updates through
`75888df9`. Both compilers still match every original observation.

Before implementation, all three providers passed real Core admission and the
checked query, but Surface rejected their consumed-input shape specifically.
The retaining provider separately passed 64 Reference / 192 native observations
per compiler, its direct Core writeback witness and both controls. A D38 baseline
repeated the provider admissions, projections and specific Surface refusals.

[The complete record](../../../../docs/spec/results/surface-consumed-words.json)
retains execution pins, observations, commands, diagnostics and failed harness
attempts. First, the baseline expected CLI exit 1 instead of the actual structured
rejection exit 2. Later, a bypass mutation moved the call but omitted its vacancy
repair, so Core correctly rejected it. After fixing that construction, another
attempt requested a payload case absent from the frozen corpus. The final run
uses the existing `exits-09` case; no oracle or compiler behavior changed to make
these tests pass. All normal execution groups had already passed in both failed
mutation attempts; those attempts are still recorded as failed qualifications.

The retained-data checker compares every qualified observation with the literal
corpus. Corruption tests reject changed values/inputs, missing cases or sanitizer
receipts, false mutation claims and unrelated refusal diagnostics. Reversible
pooling reduces duplicate data; private path prefixes are normalized. Generated
Core/C and binaries remain local artifacts, so this is not binary attestation.

## Replay

Build the pinned Core tools first, then use a fresh artifact directory:

```sh
python3 surface/tests/libraries/consumed-words/replay.py \
  --lake /path/to/pinned/lake --cc clang \
  --core-tools-built-from BUILD_COMMIT --artifacts /tmp/consumed-clang
python3 surface/tests/libraries/consumed-words/evidence.py \
  --check docs/spec/results/surface-consumed-words.json
```

Repeat with GCC. `baseline.py` intentionally describes the **old** rejection;
run it at its recorded preimplementation revision, not as a current acceptance
test. General owner consumption, generics, borrowed values and foreign providers
remain separate profiles. These finite checks establish no token, binary-size
or runtime-speed win.
