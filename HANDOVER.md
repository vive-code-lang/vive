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

Readonly Words provider windows (#371) are implemented in this checkpoint;
paired specs are draft140 / contract151. Private span.open/call/drop adapters
release children on ordinary exits. Bounds precede later arguments, child creation
follows them. Source helper windows remain refused; whole-root controls stay.

- Core baseline: 15 Reference / 30 native plus two NULL-empty observations.
- Both Source routes: 28 Reference / 56 native plus four NULL-empty observations.
- Keep twelve normal histories, two reused whole-root controls and one Core-only
  open-failure actor separate; no general Fault-finalization/native theorem.
- Eight Source methods pass normal/-O; 47 adjacent and 81 units pass normally.
- All 50 owned executables retired: 790,504 logical bytes. No Rust outputs;
  shared active Core cache retained. No Core source/ABI/review-lock change.

Implementation `ddea7b126` and tools at `2ae0655b1` pass four histories / 15 CLI
calls; no post-edit runtime. All 414 release members restore with exact bytes/
modes/digests and saved inspection. Next freeze helper Words windows using
retained private frames and helper trap cleanup. No runtime guard is active. Receipts remain under
`/tmp/vive-word-windows-{core,source,source-corrected}-1113`; preserve the first
warning-flag, API-reader and capture-hook failures without changing their scope.
Frozen inputs are d7db3be62/c2c8b1c14; API literals are 8d5ede816. Runtime provenance
is that API checkpoint plus the retained working patch, not clean-commit evidence.

Completed static byte forwarding `c36a4874d` is fully retained at `4d2a5a220`.
Its [evidence](surface/tests/libraries/mutable-byte-forwarding/EVIDENCE.md) preserves
358 verified members and the separately corrected original-scope #369 Source
replay. The [erratum](surface/tests/libraries/mutable-byte-modules/ERRATUM.md)
withdraws the masked earlier pass claim; old failed logs stay immutable.

Core through 7af188acd is merged preserving histories; reviewed interface lock
stays 48ee9ea17 / 807 paths. Captured native tools are distinct from later Core
source performance claims. Whole-agent minimum 2×, production correctness and
full deployment parity remain open. Approved identity and root README unchanged.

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
