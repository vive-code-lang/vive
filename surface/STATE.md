# Resume Surface development

A checkpoint is a recovery point, not a pause. Continue implementation on `main`
with small Conventional Commits. Read root/surface AGENTS.md, local instructions
when present, and `active_work` in [PROGRESS.json](PROGRESS.json). Preserve peers;
coordinate overlapping Core work. Completed history is retained in Git and the
[history index](history/README.md), rather than repeated as stale next steps here.

## Current checkpoint — November 12, 2026

S-LIBRARY-009 now adds direct checked host text ==/!= after published slice
feature `8db2765a4`. No public Text value is introduced. It uses exact UTF-8,
left-before-right path reads and combined failure cleanup. It follows delivered one-hop host reads (#348)
and nested paths (#349). Inputs/diagnostics precede implementation; baseline
runtime completes before the candidate. Original fixture forecasts and first
failures remain retained with explicit reviews.

| Current evidence | Result |
| --- | --- |
| Affected host methods, normal / optimized Python | 59 /59 |
| Bytes compatibility / record methods normal / unit methods | 23 /98 /77 |
| Text runtime | 70 Reference;140 static +20 dynamic each safe/raw native |
| Serial O0/O3 builds | 30 |
| Paired reference | draft125 /contract136 |

The [text guide](tests/host-fields/text/README.md) records actual inputs,
callback/cleanup behavior, disclosed accessor adapters and correction history.
Literal-max/corrected-loop controls are Source/emission-only. Handwritten Core
uses the same path accessors; it is not a direct typed-host cost baseline.
Core source/build/ABI/review lock are unchanged by this work. The reviewed
interface remains `48ee9ea173ce7321427f14081b182f074b37d02d` (807 sources).

The broader scalar-0 frontend includes bounded domains/Bool, local/control/call
inference, modules, copyable records/outcomes/patterns and separately bounded
collection/resource connectors. Read the [implemented catalogue](spec/SPEC.md)
and [plan](PLAN.md). Root `./vive` remains a separate numeric prototype. The
bounded Surface-to-Core connector is real; full S0 integration remains open.

## Next work

#351's [text gate](tests/host-fields/text/README.md) passes its finite Source/
Core/Reference/native qualification. Contract053acda42, Sources922fefd10, manual
packet1ba9643bd, diagnosticsa124fd2e6 and harnesscd6a243d3 precede implementation.
Static and dynamic counts are recorded in that guide. A same-path getter can
return alpha/beta, so spelling is not an identity/purity/cache fact. Unequal is
successful false; right-path failure settles the retained left handles.

#353's [21-line direct-field ordering policy](tests/host-ordering/fields/README.md)
now matches all36 exactly reused stable histories and the old selected public
API. Unchanged CoreA/old Source baselines precede candidate:180 Reference and360
safe-native observations across10 serial builds. No compiler/grammar/ABI change.
Counter diagnostics reduce authored policy529/538→204/206tokens;Coreprimary
423/427 is not separately standalone-qualified. Shared setup leaves only~1.19×
in that diagnostic; whole-agent minimum2× is still open. No callback/Err0/fullword
parity follows. All20 owned outputs retired38,067,336 logical bytes.

#354 [capture contract](tests/host-fields/captures/CONTRACT.md) `c843da676` now
selects a smaller leading function-prefix field-only record/slice capture slice.
Independent lifecycle inputs precede implementation; nested/interleaved/get/call/
text initializers, copies/escape/actuals/resources are deferred. Cleanup covers
function return/trap and keeps outer captures through loops/callee boundaries. Existing incoming Host
roots and a local captured view must have distinct types and escape permissions.
Do not implement it as a raw alias or infer getter purity from readonly data.

The standalone [JSON probe](tests/host-fields/text/JSON-TRANSPORT.md) tracks #352:
pinned Lean4.19.0 paired surrogate escapes decode incorrectly while direct UTF-8
preserves the same emoji bytes. Retain first failures; input tapes use direct
UTF-8 without changing frozen manual strings/bytes or Core/native code.

Keep implementation moving: frozen expectations → focused code → Source/full-flow
checks → paired specs/checkpoint → reviewed commit → ordinary push and verified
project-board receipt. Batch broad audits/evidence at stable milestones. Do not
rerun completed historical qualifications merely because old notes say “next”.

## Evidence and recovery

- [Record guide](tests/records/README.md) and the linked resource/record/composition/
  outcome/pattern milestone guides retain delivered work through #347.
- [One-hop packet](tests/host-fields/EVIDENCE-20261112.md):150 release members,
  exact download/restore and saved inspection verified.
- [Direction/nested-path packet](tests/host-fields/paths/EVIDENCE-20261112.md):410
  verified members; original/restored saved inspection and corruption refusal.
- [Ordering composition packet](tests/host-ordering/fields/EVIDENCE-20261112.md):72
  verified members; original/restored manual-row inspection and tag corruption refusal.
- [Text packet](tests/host-fields/text/EVIDENCE-20261112.md):182 verified members;
  saved manual-row inspection preserves successful false versus trap.
- [Slice packet](tests/host-fields/slices/EVIDENCE-20261112.md):270 verified
  members and saved manual-row inspection/corruption refusal. Its
  [saved reader](tests/host-fields/slices/review_saved.py) checks manual values and
  input UTF-8 regions without executing targets. Bases/working changes and exact
  pre-portability producers remain distinct from clean-source qualification.

All 60 text native outputs were retired:113,298,136 summed logical bytes;
allocated blocks were not measured. No Cargo cache/new Core build was created.
The shared roughly2 GiB Core Lean cache remains for active consumers. Do not
remove another agent's active outputs or toolchains.

General resources/concurrency, broader traversal, public custody tooling,
minimum2× whole-agent costs, native refinement and full deployment parity remain
open. Preserve SSH alongside the other resource profiles. Check local coordination
state and the board periodically; do not claim a live watcher without automation.
