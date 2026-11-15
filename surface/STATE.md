# Resume Surface development

Continue autonomously on main; no owner pause. Root integrates focused Conventional
Commits, preserves teammate history and verifies every push notice. Read
[PLAN](PLAN.md), [PROGRESS](PROGRESS.json) and local instructions for active holds.

## Current implementation

The bounded scope connector supports one child, foreground work and immediate
await, with pure setup and ordinary post-join control. Source-known copyable
records/outcomes compose as outputs; named copyable records now also compose as
inputs. Each scalar/record occurrence receives separate snapshots. One original
normal readonly Bytes input instead uses existing typed immutable sharing.
Original edit bindings, including call-local readonly downgrades, are rejected.
Application errors, launch refusal and joined traps retain distinct policies.

| Slice | Implementation / runtime | Qualification |
| --- | --- | --- |
| Spawn authority and first child | 9ab86d868 / 9467424a4 | [18 Reference / 40 native per GCC/Clang, reused corpus](tests/concurrency/scalar-pair/QUALIFIED.json) |
| Post-join scalar control | 46b1b55f7 / 61a25ae6d | [16 Reference / 36 native](tests/concurrency/joined-control/QUALIFIED.json) |
| Pure scalar setup | 03111068c / f6775c9fb | [12 Reference / 32 native](tests/concurrency/scalar-prelude/QUALIFIED.json) |
| Result worker values | 2cc34366f | [16 Reference / 36 native](tests/concurrency/result-workers/QUALIFIED.json) |
| Pure helper propagation | 29a98b7eb / 3d1f729a4 | [22 Reference / 48 native, reused eight plus three post-model histories](tests/concurrency/result-propagation/QUALIFIED.json) |
| Public/imported workers | 3f657930e / e240aa176 | [44 Reference / 96 native, eleven reused histories](tests/concurrency/public-workers/QUALIFIED.json) |
| Joined-tail propagation | ae004040b / 442269836 | [16 Reference / 36 native](tests/concurrency/joined-propagation/QUALIFIED.json) |
| Named outcomes | 11189fdc5 / d7e7cdf65 | [16 Reference / 36 native](tests/concurrency/named-outcome-workers/QUALIFIED.json) |
| Direct record outputs | d4872ab15 / 74f6dd4fb | [16 Reference / 36 native](tests/concurrency/record-workers/QUALIFIED.json) |
| Record-bearing outcome outputs | a4ba0ffb5 / e0f238795 | [16 Reference / 36 native](tests/concurrency/record-outcome-workers/QUALIFIED.json) |
| Shared incoming readonly Bytes | 2bd7b2e98 / fbaa8e022 | [16 Reference / 36 native, full backing/canaries](tests/concurrency/readonly-byte-workers/QUALIFIED.json) |
| Copied record inputs | 975dbdd92 / e41088e75 | [16 Reference / 36 native, two entries and eight total contexts](tests/concurrency/record-captures/QUALIFIED.json) |
| Copied Source outcome inputs | 95f3400d1 / 38cf3b4f1 | [16 Reference / 36 native, saved Packet/Result copies](tests/concurrency/outcome-captures/QUALIFIED.json) |
| Serial byte traversal composition | 2c32ee788 | [16 Reference / 32 pointer / 32 value](tests/libraries/scoped-byte-traversal/QUALIFIED.json) |

Call modes and interfaces repeat their declared histories; observation counts are
not additional independent cases. Actual Core capture structure and Linux pthread
phases are recorded separately from public weighted values. Private task record/
outcome words and read/helper counts remain UNOBSERVED where stated.

The record-input packet first refused unsupported dotted field replacement.
Syntax adaptation d5da1f975 uses equivalent whole Point replacement; CASES.json
remains byte-identical to 8be1d2f85. The adapted source then refused record task
actuals before implementation. Both original failures are retained. Ninety focused
methods pass normal and optimized Python after the feature.

## Full regression and retained evidence

Latest full at6c9b2681f passes 2,837 tests in 502.748 seconds, actual test exit 0,
detached completion record 0 and stable HEAD. It includes readonly Bytes and direct
record inputs plus prior worker/effect/output slices, and precedes the outcome
input feature. That feature separately passes 95 focused methods normal/-O and
16 Reference / 36 native observations, all 52 commands and runner/supervisor exits
0. Private input words/padding remain UNOBSERVED. No fresh full after it yet.
Earlier passing and failed runs remain at their original revisions. The imported
public-effect correction keeps Source exports independent of native/link visibility;
see [its separate qualification](tests/effects/imported-bounds/QUALIFIED.json).

[Record/output evidence](../docs/research/results/task-record-values-linux.json)
and [readonly byte evidence](../docs/research/results/readonly-byte-workers-linux.json)
are release-uploaded, fresh-download and offline verified. The separate
[record-input group](../docs/research/results/record-task-captures-linux.json)
retains its gate and completed full 2,837 checkpoint; outcome-input retention is
next. Earlier peer mixed-width and callback-event gates retain their own
conditions in the [Result status](tests/concurrency/result-workers/STATUS.md#mixed-width-workers)
and [traversal guide](tests/libraries/scoped-byte-traversal/README.md).

## Next work

Outcome inputs now qualify: known Source Packet/Result values receive separate
complete snapshots, including tags and record payloads. Workers may replace local
copies without changing saved values, the opposite arm or parent originals.
Prelude construction/assignment is admitted; matching/propagation and early return
before launch, owning/Core-backed variants and wider task graphs stay excluded.

Next qualify the two-stage Words frame and integrate Jeff's package adapter.
The exact Core prototype passes admission for three procedures, but runtime is
unrun and Source Words task inputs remain excluded. The outer frame opens two
readonly child spans, ordinary-calls a helper with distinct incoming spans, then
drops children after join. This preserves direct-local/duplicate-actual refusals;
it does not apply Core's Bytes-only input duplication rule to spans. Source
launch/trap policy and adapter overhead still need their separate review/gate.

Jeff owns the mixed-package adapter/driver. Our [independent packet](tests/package-interop/independent/CONTRACT.md)
is frozen at7716052bf: twelve manual runtime rows, seven static obligations and
five reused effect cases. Jeff reports all twelve Reference/native pointer rows,
seven static refusals and five effects passed on M5; producing code/receipts are
not yet locally published/intaken. Do not present this as a fresh Linux run. Preserve
application Err versus trap, narrowing checks, nominal origins and snapshots.

Broader tasks/resources, nested or independently fallible spawns, cancellation,
generic traversal Plan binding and complete agent-cost gates remain open. Earlier
owner, collection, host and tool milestones stay at their saved pins; use the
[feature ledger](FEATURES.md), [wrapper guide](tests/records/owned-wrappers/README.md)
and [history](history/README.md) instead of recreating delivered slices.

Paired D206/C217; reviewed Core16c39a49d/814 paths, no new Core ABI/source-lock
change. Atlas [localhost:8791](http://localhost:8791/) serves earlier D204:
1,154 HTML pages / 189,462 local links, build/static exits 0; no fresh browser.
Port8787 belongs to another project. Six latest receiver ELF products retired,
114,688 allocated bytes; no owned Rust outputs. Shared active Core cache (~2 GiB)
is retained for imminent gates. Prebuilt tool association remains UNKNOWN.
No native theorem, speedup, minimum whole-agent token gate or full-language
completion is claimed.
