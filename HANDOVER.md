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

The concise recovery record is `surface/STATE.md`, with machine state in
`surface/PROGRESS.json`. The contextual operation-constant correction #359 is
published at `54d9d911c`: literal values beyond their contextual interval must
contribute to overflow-elision bounds. Ten informed cases preserve authored Core
positive, pre-fix Source negative and corrected Source positive separately.
Division #358 remains qualified at its own pins. Their verified release restore
groups are `division-numeric` and `contextual-literals`; use their packet guides.

Eager numeric bitwise #360 is published at `72fe6c7a2`. Contract `9b54024a4`, Source
`43f0cefec`, complete manual packet `cb52e1f08` precede implementation. Admit
&, ^ and | with nominal selected-result guards, eager ordered operands and
preserved intermediate failures. Shifts/complement are deferred. Existing Core
operations suffice; `..` stays a contextual count/byte-window separator.

Its original30/six histories pass108 Reference,180 numeric native and36 host
observations per safe/raw route.42 numeric methods pass in both Python modes;
40 host/77 unit methods pass normally. D130/C141/14 grammar examples pass. All172
owned outputs retired90,466,600 logical bytes. Raw receipts are at
`/tmp/vive-bitwise-runtime-1112`; verified release group `bitwise-numeric`
restores its387members exactly.

Checked shifts #361 are published at `1dc9e1d53`: independent count domains,
internal literal counts, count>=64 traps and actual-data left-loss guards.
Its original24/six histories pass90 Reference/144 numeric native/36 host per
safe/raw route,50numeric methods per Python mode and77units. Separate4CLI+4API/
context calls pass; D131/C142/15examples. All124 outputs retired67,860,128 logical
bytes. Exact runtime/separate tool receipts restore as297+20 members of
`shifts-numeric`; no new target run is implied.

CRC #362 is implemented at `31f9e46f6` without compiler/Core changes. The
original 1.2KB Source program passes54 Reference/108 native observations,
including separately labeled provider refusals;6Source methods per Python mode,
77units and actual normal CLI check/API pass.24 binaries retired431,160logical
bytes. Read `surface/tests/algorithms/crc32/README.md`; verified restore group `crc32-composition` retains129members, including
the first zero-build relative-Lake failure and exact corrected producer. Native qualification retains aa2996388 inputs
and captured tool identities. Later merged Core guard/exact-shift/probe work is
not fresh native evidence; post-merge23Source/static spec checks pass.

Jeff independently reproduced/benchmarked the fixture at0aeafc5fd; same-algorithm
parity and library gains motivate bounded Bytes module reuse. Contracta0eff with
authorityclarification1c7, Source/API/refusal freeze9aba and harnessde8 are ready;
private count_iteration patch waits standalone baseline before integration. No size/speed/deployment or whole-agent gain follows yet.

Root owns integration/specs/GitHub/publishing. Compiler and test roles work in
parallel with separate scopes; do not move shared HEAD during an announced
qualification guard. Private patch preparation is not published implementation.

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
