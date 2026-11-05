# Borrowed host-ordering controls

This is the next contract freeze for [#74](https://github.com/vive-code-lang/vive/issues/74),
following the [metadata prerequisite](../../../docs/research/results/host-schema-selection/summary.json).
A bounded development Source host frontend is implemented; full-flow qualification
and the wider host language remain open. Read the
[cross-layer plan](../../../docs/research/host-ordering-contracts.md) before
confusing packed, prepared-token and original-object host controls.

The [36 stable ordering cases](behavior.json), frozen at `4dcb3af2d`, were
manually derived before a receiver. Root and Astra reviews agree on their
literal decisions; neither Core nor a retained Python/Rust oracle generated
these expectations. Code zero is ordinary successful ineligibility.

The [twelve provider controls](provider-cases.json), frozen at `794c15428`,
separately preserve legitimate error zero, nonzero errors, wide/maximal payloads,
and successful false-as-zero. `public_host` means Reference `runHostObserved`:
its false outcome publishes no words. Direct native Rust with a result live on
both exits instead retains `(false,value)`. The
[checked capture wrappers](capture.vive) make internal error fields observable
through successful tag/value results.

[provider.vive](provider.vive) and the capture wrappers have actual Core
admission preflights (seven/thirteen procedures). The
[input-only Reference observer](HostReference.lean) typechecks. Its input tape
contains only identifiers, procedures and host values; expected answers stay
with the receiver. The [Core-only receipt](../../../docs/research/results/host-ordering/core.json.gz)
now passes 36 ordering, twelve direct-provider and twelve checked-capture
Reference observations at `0c76589f6`, using actually refreshed Core tools from
`27a5641a3`. All three providers pass checking and authored declaration masks.
This older receipt retains its original pin; the fresh qualification below is
separate. Source host admission and execution were unimplemented at that
Core-only checkpoint; current frontend status is below.
The first capture authoring attempt used a bare empty `err`; Core rejected it
before execution. The corrected `err -` preserves the existing header rule and
all frozen values/exit predictions.

## Fresh qualification after the Core handoff

The [integrated Core build](../../../docs/research/results/host-ordering/core-build.json.gz)
at `9edab289d` completes all 829 targets for `vive`,
`nativeC`, `nativeRust` and `declarations`. At `de3bcff20`, the
[fresh Core receipt](../../../docs/research/results/host-ordering/core-current.json.gz)
passes the same 60 Reference observations, three provider admissions and ten
commands. It preserves Jeff's typed places, last-use loans, variants, key
policies and checked byte windows. The paired draft.82/contract93 and its 779
reviewed sources stay intact; no Core or Surface semantic rule changes here.

At `5074055ad`, the [native receipt](../../../docs/research/results/host-ordering/native.json.gz)
passes thirteen actual exports, 26 sequential Rust builds at `-O0`/`-O3`, and
120 observations over the frozen inputs. An independent declaration/ABI table
checks the exact roots and result carriers. Field-only safe Rust bindings use
the original `Vec`/`String` records. Each observed call retains its inputs and
records zero attempts through the four instrumented `GlobalAlloc` methods;
input construction, snapshot cloning, comparison and printing are outside that
scope. This is finite functional evidence with a trusted observer, not a purity,
allocation, no-copy, lifetime or native-refinement theorem.

The [first native attempt](../../../docs/research/results/host-ordering/native-failed.json.gz)
failed its first Rust build with E0308, before execution. Its higher-ranked
function-pointer coercion was too general for the renderer's early-bound
lifetime. The [explicit correction](native-corrections.json) checks the same
authored signature inside a generic borrow forwarder. Core, original freezes
and literal answers are unchanged. The failed attempt is never a qualified run.

Twenty focused groups pass ordinary and optimized Python: eight Core receipt
groups, nine native receipt groups and three process-management groups. They
reject altered freezes/source text, omitted calls, wrong prerequisite paths,
erased error payloads and relabelled allocation/mutation observations. The full
Surface suite passed 1,187 tests before the nine new native receipt groups.
The incoming standalone variant client also passes Reference/native C. Paired
conformance passes 227 fixtures, 23 bounded oracle inputs, 47 native storage
programs and four native Rust-host inputs. These are distinct evidence sets.

The [cleanup record](../../../docs/research/results/host-ordering/cleanup.json)
retires 26 completed owned Rust executables, recovering 96,985,088 allocated
bytes. Generated sources, input tapes and raw reports remain; the active Core
Lean tool cache stays available. No Cargo target was created.

The actual Source forms, guards, helper forwarding and rejection behavior are
now [frozen as an informed trial](source-plan.json) at `062c7bfb8`: 41 Source
cases and thirteen metadata-authority controls. These controls alone
add no Source capability, lifetime/purity theorem, sortedness guarantee,
performance result or whole-agent token result.

## Source baseline and parser preparation

Before compiler changes, the [public check/API baseline](../../../docs/research/results/host-source-baseline/baseline.json.gz)
at `77e74ffcb` passes all 89 test commands and 174 ordered Git guards. It runs
41 checks and 41 APIs, preserves the two existing scalar identifiers named
`host`, and records 39 prospective-form refusals without calibrating the future
candidate diagnoses. Two provider admissions and four checked snapshots retain
exact frozen source contents and schema identity. Seven actual-receipt groups
pass ordinary and optimized Python. See the
[baseline index](../../../docs/research/results/host-source-baseline/summary.json).

Parser preparation at `27cc9c315` represents contextual `host Order` as an
immutable type reference, distinct from a Source domain named `Order`. Existing
`host` domains/functions and qualified `host.Reply` imports keep their meaning.
At that preparatory checkpoint, temporary gates rejected these references before
binding and prevented fallback to a scalar domain named `host`. Those historical
parser results alone were not Host admission or execution evidence.

## Bounded Source frontend implementation

The checked catalogue at `e56e6fb79`, exact retained binder at `20f607256` and
integrated frontend at `2f6b6990b` implement
[S-LIBRARY-005](../../spec/SPEC.md#host-data-and-foreign-calls). Explicit host
identities, complete public schemas, selected API/context closure and typed
inline/shared forwarding replace the temporary gates. An unused root still
requires its provider schema. Raw byte/word capabilities confer no host grant;
construction, storage, escape, implicit inputs and broad mixtures remain excluded.

All 1,253 Surface Python tests pass without skips; 47 focused new/legacy groups
pass under optimized Python. The frozen 41-case cohort matches 19 admissions and
22 specific refusals. A development pilot admits 38 actual Core clients across
both strategies; it used explicitly dirty inputs and is not a guarded runtime
qualification. Review repaired an accidental legacy Word diagnostic change and
missing full-source context schemas without changing the old oracles.

The next receiver covers 15 Source cases and 74 frozen histories through both
strategies: 148 Reference and 296 native observations are planned, not run.
Four other admitted Source cases remain admission-only. Editor/provider
freshness, target product preservation, wrong-translation controls and complete
costs also remain required. Do not relabel the baseline or prior Core-only
receipts as successful Source execution. The Source-authored ordering algorithm
and whole-agent minimum 2x gate remain open under #74.

Reproduce the Core-only gate with clean guarded inputs and a fresh ignored
output directory:

```sh
.venv/bin/python surface/tests/host-ordering/check_core.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/host-ordering-core
```

The [native ABI plan](native-plan.json) precedes its receiver. Direct false
tuples retain error fields; optional capture outputs retain their distinct
public publication rule. Reproduce the complete native gate after a fresh Core
run with matching tools and retained input tapes:

```sh
.venv/bin/python surface/tests/host-ordering/run_native.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --core-controls .local/host-ordering-core/report.json \
  --artifacts .local/host-ordering-native
```

The [receipt index](../../../docs/research/results/host-ordering/summary.json)
links exact source/tool pins and the failed attempt. The validator checks
receipt consistency; it does not authenticate execution of an arbitrary report.
