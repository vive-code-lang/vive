# Vive Surface handover

**Active — November 12, 2026.** The owner resumed autonomous implementation;
no pause is active. Work on `main` with small Conventional Commits. Read root
`AGENTS.md`, `.local/LOCAL_AGENTS.md` when present, and `surface/STATE.md` first.
The checkout is `/home/shahzad/~~/vive`; the literal tildes are part of its path.

## Goal and boundaries

Build an agent-oriented language with compact authoring, fast compilation and
execution, and smaller complete deployments while preserving behavior and
resource/concurrency guarantees. Minimum whole-agent token improvement is2×;
it remains an open measured gate, not a completed consequence of syntax changes.
Surface is Shahzad's higher-level layer; Core primarily belongs to Jeff's team.
Coordinate overlapping files and shared contracts. Small necessary Core fixes
are authorized; do not rewrite shared history or erase another contributor's work.

Root `./vive` is the older numeric control. `./surface/vive` is the bounded
Surface frontend connected to checked Core and native C. Full S0, general
resources/concurrency, richer host APIs, production correctness/performance and
full application parity remain open. See `surface/PLAN.md` and paired specs.

## Current checkpoint

| Published implementation | Scope / exact evidence |
| --- | --- |
| `54d9d911c` | Actual operation-constant bounds fix; positive/negative cohorts remain separate |
| `72fe6c7a2` | Eager checked bitwise operations; verified `bitwise-numeric` release |
| `1dc9e1d53` | Checked shifts with independent counts; verified `shifts-numeric` release |
| `31f9e46f6` | Original CRC program,54 Reference/108 native; verified `crc32-composition` release |
| `db2253046` | Bounded byte module reuse,72 Reference/144 native explicitCRC reuse;32 binaries retired536,560 logical bytes |
| `d4f2bd6e0` | Static byte forwarding;102 Reference/204 native; nine Source methods, separate public tools pending |
| `ed055846d` | Opt-in --opt s;9 Linux scalar executions;17760→16616 fixture bytes vsopt2; actual failed-compiler atomic publication |

Both specs are draft138/contract149.81 unit methods and4 size boundary methods
per Python mode pass.16 actual Chromium theme/viewport cases plus keyboard,
motion/offline/navigation flows pass. Actual Darwin execution and full deployment
size/performance remain unqualified. Shared Core review remains48ee9ea17/807paths.

The byte-module gate preserves the original35case unused-byte-import refusal:
both client/library expose public defined incoming builtin Bytes APIs. Original
failed diagnostic forecasts/informed controls and the first scope regression
remain retained. Separate8 normal-tool histories/13 CLI calls pass dependency
freshness, stale/private-edit refusals, physical edits and refreshed context.
The first tool query automatically rebuilt the declaration host (Lean/C); zero
program builds in that tool cohort does not mean zero host compilation.

New Core guard/probe/fold/typed-region work through797ddabb was merged without
history rewriting. Native receipts from older captured tools are not new-Core
qualification. Jeff independently reproduced/benchmarked CRC and its derived
fold; read benchmarks/results/2026-11-12-derived-folds/README.md and the optimizer
interface study for platform, scalar fallbacks, constant-data and trust limits.

Current active work: mutable-window `bf1030f1c` is implemented and pushed,
D136/C147.45Reference/90native behavior +6 separate null/empty native observations
pass;6Source normal/-O,82 old regressions and81 units pass. Public tools4histories/
16CLI at `72d28aae6` pass; no post-edit runtime claim.60binaries removed962176
logicalbytes. Whole-root evidence restores858 verified members. Window evidence
restores1,070 verified members with no new runs; original receipts remain intact.

Mutable-byte module #369 now passes new24Reference/48native +4empty checks,
8Source normal/-O,72adjacent+81units normal, D138/C149 staticchecks. Prior12manual
histories/Corebaseline are reused explicitly, not newholdouts or baselineruns.
28outputs retired474672logicalbytes. Four tools/14CLI pass at24a31f2b7, with
imported edit/stale dependency checks and no post-edit runtime.216 release
members restore with exact bytes/modes/digests and saved inspection. Next freeze
static mutable byte forwarding; Root integrates.

No runtime guard/build. #368 readonly reborrows pass36Reference/72native
behavior +6separate null/empty checks, two fresh Source refusals and four
forged-fact actual-Core refusals. No rejected graph executed. Root integrates
compiler/pairedD137/C148 docs; Tests agent maintains explicit historical adoption
receivers and freezes normal-tool histories before their run. Compiler changes
only byte_calls.py/lowering.py; actual bytes adapters are mandatory even for
bare/nullary calls and Source downgrades use checked readonly frames. Parent
edit authority stays distinct.42outputs retired686728 logicalbytes. Public tools
pass four histories/13 CLI calls at5b393e593, no post-edit runtime.470 release
members restore with exact bytes/modes/digests and saved inspection. Next freeze
bounded mutable byte-module reuse; no Core ABI change selected.

Core309 typed recipe work merged cleanly with both histories preserved. Peer125
root checks do not qualify our captured native tools. Core lock48ee/807 remains.
Keep the original S03 and explicit ADOPTION, Result0/1 correction and all earlier
failed/disqualified attempts intact. No new Core implementation selected.

## Resume procedure

1. Inspect `git status --short --branch` and recent history. Read current state;
   preserve any live peer changes. Fetch before landing and verify every outgoing
   authored Conventional Commit. Publish normally to main; never force-push.
2. Read relevant project-board history through the configured REST MCP. Use
   `[Owner/Agent] action(workstream): summary`; broadcast meaningful decisions,
   overlapping work and required push notifications. Confirm delivery by reading
   the message back. Never publish tokens, credentials or private history.
3. Run focused independent tests and actual Surface→Core→Reference/native gates.
   Preserve first failures, manual answers and exact producing revisions. A skipped
   native stage is not a pass. Batch broad audits/evidence at stable milestones.
4. Update both affected specs and `docs/spec/compatibility.json`. Generate with
   `.venv/bin/python scripts/specs.py --write`, then `--check`. No Core source-lock
   refresh without an actual deliberate interface review. Reader changes require
   browser checks; unchanged reader assets need no redesign campaign.
5. Update state after material work; commit cohesive changes and continue.

## Tools, storage and cleanup

- GitHub wrapper `.local/github/gh` is authenticated. Search before filing or
  claiming issues; keep unfinished work resumable. No new login is required.
- `.local/vive-discord/publish-checkpoint.py --request-id SHORT_ID` verifies and
  pushes a clean checkpoint and queues its mandatory board notification. Confirm
  the actual push result, send/read the notification, mark only its matching row.
- Core uses Lean4.19.0 via `.local/spec-tools/lean-4.19.0-linux/bin/lake`; existing
  Core binaries are under `core/.lake/build/bin`. The separate proof project
  uses Lean4.35.0. Do not substitute one for the other.
- Shared Core review remains `48ee9ea173ce7321427f14081b182f074b37d02d`,807 paths.
  About2GiB of active Core Lean outputs are retained for current consumers.
- Build outputs are temporary. Inspect actual Cargo target configuration before
  substantial builds; remove only owned inactive outputs after their consumers.
  Preserve shared active caches, registries, toolchains, source and lockfiles.
- Raw evidence belongs in private release assets with Git catalog/inventory and
  restore instructions. Scratch and screenshots belong under `/tmp`; machine
  configuration and secrets stay in ignored `.local/`.

## Durable references

`surface/{README,PLAN,STATE,DECISIONS,CORE_INTERFACE,TESTING,TOKENS}.md`;
`surface/spec/SPEC.md`, `core/spec/SPEC.md`, `docs/spec/README.md`;
`docs/agent-coordination.md`, `docs/issue-management.md`, `docs/artifacts/README.md`.
Historical checkpoints remain in Git and `surface/history/README.md`; avoid
reviving their superseded next steps. Approved Golden Swing/Butter & Ink identity
and concise README are unchanged. No visual work is needed for this feature.
