# Resume Surface development

A checkpoint is a recovery point, not a pause. Continue implementation on `main`
with small Conventional Commits. Read root/surface AGENTS.md, local instructions
when present, and `active_work` in [PROGRESS.json](PROGRESS.json). Preserve peers;
coordinate overlapping Core work. Completed history is retained in Git and the
[history index](history/README.md), rather than repeated as stale next steps here.

## Current checkpoint — November 12, 2026

Published feature `8db2765a4` adds S-LIBRARY-008 checked host-slice lengths and one
indexed host-record scalar leaf. It follows delivered one-hop host reads (#348)
and nested paths (#349). Inputs/diagnostics precede implementation; baseline
runtime completes before the candidate. Original fixture forecasts and first
failures remain retained with explicit reviews.

| Current evidence | Result |
| --- | --- |
| Affected host methods, normal / optimized Python | 51 /51 |
| Bytes compatibility / record methods normal / unit methods | 23 /98 /77 |
| Slice runtime | 70 Reference;140 static +20 dynamic each safe/raw native |
| Serial O0/O3 builds | 50 |
| Paired reference | draft124 /contract135 |

The [slice guide](tests/host-fields/slices/README.md) records actual inputs,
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

#351 selects direct host-text `==`/`!=` for the remaining ordering operations.
The [contract](tests/host-fields/text/CONTRACT.md) is frozen at `053acda42`.
Freeze independent inputs and explicit Core/accessor baselines before code.
Keep text as an internal comparison handle. A right-side trap must settle the
retained left handles. No public Text, storage/aliases/actuals/escape/resources,
normalization or purity/cache assumption is implied. The assessment is not an
implemented feature or complete ordering replacement. Coordinate the selected
contract with both agents; Root owns integration, specs and publishing.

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
- [Slice packet](tests/host-fields/slices/EVIDENCE-20261112.md):270 verified
  members and saved manual-row inspection/corruption refusal. Its
  [saved reader](tests/host-fields/slices/review_saved.py) checks manual values and
  input UTF-8 regions without executing targets. Bases/working changes and exact
  pre-portability producers remain distinct from clean-source qualification.

All 100 slice native outputs were retired:188,375,592 summed logical bytes;
allocated blocks were not measured. No Cargo cache/new Core build was created.
The shared roughly2 GiB Core Lean cache remains for active consumers. Do not
remove another agent's active outputs or toolchains.

General resources/concurrency, broader traversal, public custody tooling,
minimum2× whole-agent costs, native refinement and full deployment parity remain
open. Preserve SSH alongside the other resource profiles. Check local coordination
state and the board periodically; do not claim a live watcher without automation.
