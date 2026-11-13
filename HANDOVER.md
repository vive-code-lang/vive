# Vive Surface handover

**Active — November 13, 2026 (UTC).** The owner resumed autonomous implementation;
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

Static mutable byte forwarding (#370) is implemented in this checkpoint; both
specs are draft139 / contract150. The three-site compiler change derives exact
builtin Bytes access from the checked public target, keeps roots unbound and
rechecks complete original/Linked authority without requiring count loops.

- Static clients: 26 Reference / 52 native behavior observations plus four
  separate native empty-buffer checks.
- Explicit seeded control: two Reference / four native. Prior manual effects
  and Core baseline are reused explicitly, not new holdouts or baseline runs.
- Affected Source: 25 methods normal/-O; Root independently passes 72 adjacent
  methods and 81 units normally. Paired specs pass.
- Cleanup: all 36 owned native outputs retired, 600,880 logical bytes. No Rust
  builds; shared active Core Lean cache remains for current consumers.

Implementation `c36a4874d` and normal tools at `198d48473` pass four histories /
13 CLI calls without post-edit runtime. All 358 release members freshly restore
with exact bytes/modes/digests and optimized saved inspection. Next review/freeze
provider-only readonly Words windows using existing local span.open/drop; Source
helper windows remain a later slice. No runtime guard is active. The working receipts
are `/tmp/vive-mutable-byte-forwarding-1113`; preserve all first failures. A restart
must not rerun completed native campaigns just to recreate progress output.

The [module Source-test erratum](surface/tests/libraries/mutable-byte-modules/ERRATUM.md)
withdraws a masked prior eight-method pass claim. Corrected ORIGINAL-scope replay
passes normal/-O against all 46 compiler files from exact `24a31f2b7`, preserving
old N10 refusal. Current forwarding-scope adoption is separate. No production,
API or numerical-oracle repair follows; failed logs remain immutable.

Completed byte-access guides retain earlier qualification and restore commands:
[readonly loans](surface/tests/libraries/byte-reborrows/EVIDENCE.md),
[mutable modules](surface/tests/libraries/mutable-byte-modules/EVIDENCE.md),
[mutable windows](surface/tests/libraries/mutable-bytes/windows/EVIDENCE.md).
Their histories, reused rows, native-only observations and public tools are not
independent counts to aggregate into a whole-language claim.

Core source through `7af188acd` was merged preserving both histories. Peer loop/
CRC performance reports do not qualify our older captured native tools. Reviewed
interface lock remains `48ee9ea17` / 807 paths; no new Core ABI is selected.
The approved identity and concise root README are unchanged. Minimum whole-agent
2×, full deployment parity and production/native correctness remain open.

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
