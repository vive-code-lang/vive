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
with the receiver. The [Core-only receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-ordering/core.json.gz)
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

The [integrated Core build](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-ordering/core-build.json.gz)
at `9edab289d` completes all 829 targets for `vive`,
`nativeC`, `nativeRust` and `declarations`. At `de3bcff20`, the
[fresh Core receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-ordering/core-current.json.gz)
passes the same 60 Reference observations, three provider admissions and ten
commands. It preserves Jeff's typed places, last-use loans, variants, key
policies and checked byte windows. The paired draft.82/contract93 and its 779
reviewed sources stay intact; no Core or Surface semantic rule changes here.

At `5074055ad`, the [native receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-ordering/native.json.gz)
passes thirteen actual exports, 26 sequential Rust builds at `-O0`/`-O3`, and
120 observations over the frozen inputs. An independent declaration/ABI table
checks the exact roots and result carriers. Field-only safe Rust bindings use
the original `Vec`/`String` records. Each observed call retains its inputs and
records zero attempts through the four instrumented `GlobalAlloc` methods;
input construction, snapshot cloning, comparison and printing are outside that
scope. This is finite functional evidence with a trusted observer, not a purity,
allocation, no-copy, lifetime or native-refinement theorem.

The [first native attempt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-ordering/native-failed.json.gz)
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

Before compiler changes, the [public check/API baseline](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-source-baseline/baseline.json.gz)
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

## First Source runtime replay

The [guarded runtime receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-source-runtime/runtime.json.gz)
at `3ab059929` uses actual Core tools built at `69b1e55aa`. Across 15 Source
cases and 74 frozen Source-case/input histories, both emission styles pass 30
checked Core units, 148 Reference observations, 30 Rust exports, 60 sequential
O0/O3 builds and 296 native observations. Fifteen public checks/APIs and complete
before/after provider snapshots are included in 545 retained commands. The
[summary](../../../docs/research/results/host-source-runtime/summary.json) records
all counters and exact pins. Four other admitted Source cases remain
admission-only. These are repeated observations of 74 histories, not 148 distinct
semantic scenarios.

Err(0), Err(7), successful zero, allowed 256 and domain traps retain their
separate tags/publication. Selected guards run even when a caller discards the
reply. The Rust observer uses field-only host bindings and a concrete-lifetime
function signature; the compiled ABI is authored independently of emitted
metadata. This run uses rustc 1.87 / LLVM 20.1.1 on Linux x86-64. Its trusted
allocator observer records zero method attempts during the measured calls and
unchanged caller inputs; setup, snapshot cloning and printing remain outside
that scope.

All 60 owned binaries are retired after their consumers exit, recovering
224,002,048 allocated bytes. Generated sources, maps, tapes and reports remain.
Four actual-receipt regression groups and fourteen synthetic receiver groups
pass ordinary and optimized Python. Neither receipt validation nor these calls
prove universal no-copy, purity, lifetime or native-refinement properties.

Reproduce with fresh matching Core tools, clean guarded inputs, their full
40-character build revision and a new ignored artifact directory:

```sh
.venv/bin/python surface/tests/host-ordering/run_source_runtime.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/host-source-runtime
```

The editor/provider and admitted wrong-translation gates below are now qualified
within their finite scope. The separate backend-target extension and complete
costs remain required. Do not relabel
the earlier baseline or Core-only receipts as Source execution. The
Source-authored ordering algorithm and whole-agent minimum 2x gate stay open
under #74.

## Unsupported target product preservation

The [eight-control receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/host-source-targets/targets.json.gz)
at `a026f6ace`, using actual matching Core tools `211114b2e`, passes 28 actors
and 131 ordered source guards. Fresh checking/API prerequisites establish the
valid host Source before each refusal. Standalone `emit-core`, `run` and `build`
return `S_VIEW` with existing or absent product/map files preserved. Grouped
existing output returns `S_OUTPUT_EXISTS` before planning; grouped absent output
returns `S_LIBRARY` because that route supplies no provider. These are distinct
publication boundaries, not additional host admissions.

Every protected Source/provider byte, permission mode, recursive product entry,
empty directory and absent path is unchanged. The
[summary](../../../docs/research/results/host-source-targets/summary.json) retains
the exact source/tool pins and scope. Fourteen synthetic/filesystem observer
groups and three actual-receipt groups pass ordinary and optimized Python.
No Source program, Reference/native observer, Rust build or backend-extension
case executes in this gate. Product checks and reviewed control flow do not
constitute process tracing or a universal publication theorem.

```sh
.venv/bin/python surface/tests/host-ordering/check_targets.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/host-source-targets
```

The [target packet](targets-plan.json) keeps five backend-body leads separately
unqualified. The [editor/provider histories](tools-plan.json) and
[ABI/behavior mutations](mutations-plan.json) were independently frozen before
their qualified campaigns below. The [prerequisite review](mutations-dependency-review.json) permits
only two exact, reviewed Core documentation deltas, requires the whole reviewed
Core tree, and records the unknown historical compiler environment rather than
asserting equivalence. The plans themselves add no runtime or performance evidence.

## ABI and behavior counterexamples

The [guarded mutation receipt](../../../docs/research/results/host-source-mutations/summary.json)
at `c4f4867b7`, using actual tools built at `15e1c040f`, passes 149 actors and
218 ordered Git guards. Four altered entry signatures still pass Core admission
but fail the independently specified ABI shape; they stop before execution.
Ten type-correct semantic mutants lose error payloads, confuse error/success
tags or relax selected/ignored payload guards. Fourteen Reference and fourteen
O3 native observations expose all ten changed witnesses while preserving four
success siblings. Two exchanged nominal call arguments instead refuse in Core;
they are not counted as behavioral detections.

The complete earlier functional receipt remains a prerequisite. All ten fresh
original semantic Rust exports match their earlier artifacts before mutation.
The new run records its own unset loop profile; the historical value remains
unknown. The exact reviewed Core documentation delta is not an exemption for
arbitrary later source changes. All ten owned executables are retired, recovering
37,003,264 allocated bytes. Sixteen synthetic and four actual-receipt groups
pass ordinary and optimized Python. An independent read-only literal audit
found no contradiction; it is not an independent compiler or execution rerun.

```sh
.venv/bin/python surface/tests/host-ordering/run_source_mutations.py \
  --functional-report docs/research/results/host-source-runtime/runtime.json.gz \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/host-source-mutations
```

## Provider-aware editing and context

The [editor receipt](../../../docs/research/results/host-source-tools/summary.json)
at `3f66d20ce`, with actual Core tools `15e1c040f`, passes 204 actors and 851
ordered Git guards. Two public body edits change the independently specified
answers through eight Core clients, 24 Reference observations and 48 native
observations across sixteen sequential O0/O3 builds. Selected, full-source and
automatic contexts preserve their different schema scopes. Public inspection
and direct inspection agree on provider-bound metadata.

Six stale revisions reject after direct/imported Source changes, private
provider-body changes, equal-content provider-entry retargeting or Core import
symlink retargeting. Two invalid host edits reject `S_VIEW`. Every actor checks
the complete protected fixture/provider tree, including modes, original files,
link targets and leftover entries. The successful edit changes only its selected
body. A separate field-order control changes the API schema fingerprint without
claiming that old runtime tapes exercise the changed schema.

Provider-free inspection exits successfully as an inspection operation while
reporting `surface-check-failed`/`S_LIBRARY`; provider-free apply and checked
context refuse. An exit code alone does not imply language admission. Source-only
context revisions and combined Source/provider edit revisions remain distinct.
The receipt retains two non-secret original path-component bases to recompute
the existing Git-blob revision protocol after relocation. Normalized labels are
not anonymization; this metadata is outside the portable language API.

The [first failed preflight](../../../docs/research/results/host-source-tools/failed-absolute-import-summary.json)
rejected an absolute template import on actor four, before Source/runtime/build
execution. The separately frozen [fixture correction](tools-corrections.json)
materializes relative imports to the same providers without changing Core,
the original packet or any literal answer. Thirteen synthetic receipt groups,
three filesystem/interruption groups and four actual-receipt groups pass ordinary
and optimized Python. All sixteen executables are retired, recovering 59,719,680
allocated bytes. Generated Core, Rust, maps, observers and tapes are verified
again after their final consumers. These informed finite controls do not prove
general edit coherence, purity or host lifetime safety.

```sh
.venv/bin/python surface/tests/host-ordering/run_source_tools.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --artifacts .local/host-source-tools
```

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
