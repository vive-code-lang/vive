# Resume Surface development

A checkpoint is a recovery point, not a pause. Continue implementation on `main`
with small Conventional Commits. Read root/surface AGENTS.md, local instructions
when present, and `active_work` in [PROGRESS.json](PROGRESS.json). Preserve peers;
coordinate overlapping Core work. Completed history is retained in Git and the
[history index](history/README.md), rather than repeated as stale next steps here.

## Current checkpoint — November 12, 2026

S-NUMERIC-001 now admits ordinary named nonnegative domains through the full
unsigned word transport with checked carry/high-product guards. Existing narrow
Core/API bytes stay unchanged. S-TOOL-001 encodes large Surface tool integers as
canonical decimal strings before fingerprinting; CLI input keeps S_INPUT/exit2.
Raw Core artifact JSON/ABI and count/rawadapter/capacity limits stay unchanged.
Read the [numeric guide](tests/numeric/full-word/README.md).

| Current evidence | Result |
| --- | --- |
| Numeric/scalar/literal/operation methods | 45 normal /31 optimized |
| Host /Bytes-count /records /unit methods, normal | 76 /30 /98 /77 |
| Runtime Reference | 102 math +12 informed narrow +12 capture |
| Public C native | 408 math +48 informed narrow |
| Captured Rust native | 24 each safe/raw |
| Runtime clients /object compiles | 14 /150 |
| Public CLI/JS/editor | 38 input actors /56 Node checks /2 edits |
| Separate raw Core CLI build | 1 |
| Paired reference | draft128 /contract139 |

The 34 original arithmetic, six informed narrow and four capture rows remain
separate. Actual int128 and portable-product routes pass. Pure C trap pointers
retain sentinels; Rust by-value inactive carriers remain distinct. Narrow
comparison is exact bytes, not a new runtime replay. Fourteen operation-body
evidence methods deliberately require assertions and are excluded from optimized
counts. First observer symbol-prefix and Source test-scope/profile/function
repairs remain retained; no arithmetic Source/value/production repair was needed.
Core source/ABI/lock remains48ee9ea (807 sources); no new Core/native theorem.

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

#354 leading captures pass their [finite gate](tests/host-fields/captures/README.md)
and [verified retention](tests/host-fields/captures/EVIDENCE-20261112.md).
#355's [captured ordering policy](tests/host-ordering/captured/README.md) now passes
180 Reference/360 safe native observations across ten serial builds on the exact
36 old stable cases. Captures eagerly select both roots before guards, unlike
uncaptured Source. API unchanged; callbacks/Err0/full-word parity stay open.
Its 213/215 tokens add nine versus the direct-field policy, so no source-size
win is claimed for explicit capture. All 20 outputs retired:38,058,920 logical bytes.

#356 indexed captures and #357 full-word numerics pass their finite gates.
Next select bounded division/remainder over existing Core arithmetic. Freeze
zero, quotient/remainder, nonzero-minimum and capture-cleanup behavior before
code. Internal modulo quotient must not acquire the Source result domain guard:
Positive2..U allows2%3=2 although its internal quotient is0. Count/capacity
expansion, signed/exact integers and broader lexical views stay separate.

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

All 164 numeric runtime outputs plus one published CLI artifact were retired:
22,992,824 +17,760 summed logical bytes;
allocated blocks were not measured. No Cargo cache/new Core build was created.
The shared roughly2 GiB Core Lean cache remains for active consumers. Do not
remove another agent's active outputs or toolchains.

General resources/concurrency, broader traversal, public custody tooling,
minimum2× whole-agent costs, native refinement and full deployment parity remain
open. Preserve SSH alongside the other resource profiles. Check local coordination
state and the board periodically; do not claim a live watcher without automation.
