# HANDOVER — Vive Surface

Resumed November 12, 2026; original checkpoint written November 8. Vive is an agent-oriented research language with a
higher-level Surface frontend and a Lean-checked systems Core. This document
lets another agent resume the unfinished Surface work without this conversation.

## 1. What this is

**ACTIVE: the user explicitly said “Continue” on November 12, 2026.** This applies to Shahzad's agents; other
teams follow their own owners. There is no shared Git qualification hold.

The repository is `/home/shahzad/~~/vive`; the two literal tildes are part of the
directory name. Use this root as the working directory for commands below.

## 2. Goal and governing instructions

The user wants a compact language for agents, fast compilation/execution and
smaller complete deployments without lost features or safety guarantees.
The user specified: “2x token efficiency is minimum target, you are expected to
go above and beyond that.” Independent behavior tests and actual Surface → Core
→ native tests are essential. Broad production-language completion remains open.

Historical pause instruction (superseded by the user’s November 12 “Continue”):

> Our tokens are finishing so pause at the next clean checkpoint until I ask you to continue,  and use the clause /handover skill to update handover documents for future agents

The user also questioned delays. Reduce serial research/audit/evidence overhead,
batch routine documentation, and prioritize usable language features. Preserve
required independent tests and shared semantic checks.

## 3. Hard constraints

- The user resumed on November 12. Continue authorized development; a checkpoint
  is a recovery point, not a stop instruction.
- Use `main`, small Conventional Commits and ordinary pushes. Never force-push,
  rewrite published history or erase another contributor's changes. Verify with
  `git status --short --branch` and `git log -5 --oneline`.
- Preserve private machine configuration and credentials. Never stage the
  ignored local directory, connector settings or tokens. Follow
  `/home/shahzad/~~/vive/AGENTS.md` and the machine-local instructions when present.
- Surface belongs to Shahzad's team; Core primarily belongs to Jeff's team.
  Coordinate shared files. Focused necessary Core fixes are permitted, but this
  next feature is expected to need no Core change.
- Preserve independent expected values. Do not rewrite them from compiler output
  or count missing/skipped native stages as success.
- Keep proposed, implemented, measured and unrun work distinct. Existing proofs
  do not establish native compiler correctness or full application parity.
- Preserve Apache-2.0 WITH LLVM-exception and third-party notices. Preserve the
  approved Golden Swing identity and Butter & Ink palette; no visual work is
  needed for the next feature.

## 4. Current state

Count loops now compose with defining-module opaque resource retained-edit
helpers in the working tree. The independently frozen packet remains at
`e82c65bd2`; current checks and limits are in
[surface/tests/collections/counted/modules/RESULTS.md](surface/tests/collections/counted/modules/RESULTS.md).
Actual provider/Core admission, 16 Reference and 32 native observations pass for
inline/shared lowering and `-O0`/`-O2`. 15 new and 106 affected component methods pass in both Python modes;77 unit
methods and paired draft 105 / contract 116 static checks pass. Published at
`d36dad45a`;246 raw evidence files download/restore exactly and saved rows pass. Core code/ABI and its source lock are
unchanged. Preserve original diagnostic predictions and reviewed corrections.

The preceding implementation `b7fb1af52` adds private historical inspection
capsules. Its 130-test handover regression group and the prior 391-case scalar
qualification remain historical; they were not rerun for the November 12 resume.
The roughly 2 GiB shared Core Lean cache stays available for current consumers.
No Rust outputs were created. General resources, concurrency, public custody
facts, whole-agent minimum2× costs and full deployment parity remain open.

## 5. What was just achieved

- `6ca5960d0` retained immutable inspection objects, metadata and exact worker
  output without changing public inspection or edit preconditions.
- `6d8c69238` froze the private capsule contract; `d75cc0284` saved independent
  byte expectations; `b7fb1af52` implemented the codec and necessary tests.
- Capsules retain complete host evidence and exact worker frames with scoped
  historical retrieval. Overflow and uncertain publication suppress success.
  Real disk/producer/public installation and whole-agent cost gates remain open
  under [#307](https://github.com/vive-code-lang/vive/issues/307).
- [#330](https://github.com/vive-code-lang/vive/issues/330) selects the next
  language feature: count loops inside reusable opaque collection helpers.
  Its inputs are saved; private implementation and independent tests resumed.

## 6. In flight

#331 follows #330: importer-defined retained-edit count helpers over the same
sole opaque family/provider. Independent inputs are frozen at `1d29ac8c6`.
12 new methods pass in both Python modes,121 existing methods pass normally and
combined 133 pass optimized. Actual provider/Core/Reference/native checks pass 20
Reference/40 native observations, reusing the six literal histories explicitly.
Published at `9fc49c822`; draft 106 / contract 117 passes. All 283 raw evidence
files download/restore exactly; saved observations match the frozen packet.
Next review independent strictly sequential two-family examples without widening
the existing one-live-owner bound. No new admission change is selected. Core
implementation/ABI/source lock are unchanged. Root checks Discord periodically;
no continuous watcher or shared Git hold is running.

## 7. Next step and remaining roadmap

**Continuation received.** First inspect
Git and read `/home/shahzad/~~/vive/surface/tests/collections/counted/modules/CHECKPOINT.md`.
Read relevant project-board history before touching shared interfaces.

The #330 focused implementation is published at `d36dad45a`. The three compiler files now preserve
complete module partitions and admit only defining-module count helpers. Native
histories and final component/spec checks pass; diagnostic-precedence corrections
and first failures are preserved in its evidence release. Keep source expectations independent and save the actual first
failures. VC-002/004/012 and S-ITER-002/S-MODULE-005 were reviewed; contract116
adds Surface admission without a Core ABI/source-lock change.

Continue useful S1/S2 language composition. Later gates cover held-out token
   cost, compiler budgets/invalidation, broader values/resources/concurrency,
   representation and complete application/deployment parity. The minimum
   whole-task 2× target is not passed.

The full effort is complete only when the agreed language, integration,
correctness, agent-cost and application-parity acceptance gates are met.

## 8. Where everything lives

All paths below are absolute and were checked during handover.

| Purpose | Path |
| --- | --- |
| Agent rules | `/home/shahzad/~~/vive/AGENTS.md` |
| Current Surface state | `/home/shahzad/~~/vive/surface/STATE.md` |
| Machine-readable state | `/home/shahzad/~~/vive/surface/PROGRESS.json` |
| Plan and decisions | `/home/shahzad/~~/vive/surface/PLAN.md`, `/home/shahzad/~~/vive/surface/DECISIONS.md` |
| Surface/Core references | `/home/shahzad/~~/vive/surface/spec/SPEC.md`, `/home/shahzad/~~/vive/core/spec/SPEC.md` |
| Spec maintenance | `/home/shahzad/~~/vive/docs/spec/README.md` |
| New count-loop packet | `/home/shahzad/~~/vive/surface/tests/collections/counted/modules/` |
| Count admission | `/home/shahzad/~~/vive/surface/compiler/count_iteration.py` |
| Linking and repeated checking | `/home/shahzad/~~/vive/surface/compiler/modules.py`, `/home/shahzad/~~/vive/surface/compiler/checking.py` |
| Capsule implementation/tests | `/home/shahzad/~~/vive/surface/tools/custody_capsule.py`, `/home/shahzad/~~/vive/surface/tests/component/test_custody_capsule.py` |
| Capsule scope/results guide | `/home/shahzad/~~/vive/surface/tests/context/custody-capsule/README.md` |
| Shared coordination | `/home/shahzad/~~/vive/docs/agent-coordination.md` |
| Issue workflow | `/home/shahzad/~~/vive/docs/issue-management.md` |
| Private machine context | `/home/shahzad/~~/vive/.local/LOCAL_AGENTS.md` |
| Handover verification logs | `/tmp/vive-handover-20261108-01/` |

Private memory may not load automatically in another harness. The tracked count
packet is sufficient to recover its planned inputs without private files. Local
scratch logs are optional and may disappear; do not treat them as a release asset.

## 9. Methodology and rules

Work in a short loop: independent expected behavior → focused implementation →
appropriate component/integration checks → immediate contract docs → reviewed
Conventional Commit → ordinary push and verified project-board notification.
Stage intended paths only. Preserve other contributors and published history.

Follow `/home/shahzad/~~/vive/surface/TESTING.md` and
`/home/shahzad/~~/vive/docs/spec/README.md`. Keep required checks; batch routine
evidence and documentation. Do not rerun completed historical cohorts simply
because an old plan paragraph still says “next”. Build artifacts are temporary;
clean only owned, inactive outputs after consumers finish. Preserve shared caches.

## 10. Skills, tools and commands

This handover used `/home/shahzad/.claude/skills/handover/SKILL.md`. On a later
explicit resume, the complementary `/home/shahzad/.claude/skills/handover-pick/SKILL.md`
can guide verification. Another harness can read these files manually. If absent,
follow this document and the repository rules; no model-specific tool is required.

Verified commands from `/home/shahzad/~~/vive`:

```sh
git status --short --branch
git log -5 --oneline
git rev-list --count '@{u}..HEAD'
/home/shahzad/~~/vive/.venv/bin/python /home/shahzad/~~/vive/scripts/specs.py --check
/home/shahzad/~~/vive/.venv/bin/python -B -m unittest \
  surface.tests.component.test_custody_inspection \
  surface.tests.component.test_custody_evidence \
  surface.tests.component.test_custody_provider \
  surface.tests.component.test_custody_dependencies \
  surface.tests.component.test_custody_git_objects \
  surface.tests.component.test_custody_observation \
  surface.tests.component.test_custody_refusals \
  surface.tests.component.test_custody_selection \
  surface.tests.component.test_resource_edits \
  surface.tests.component.test_context_command \
  surface.tests.component.test_provider_edit_context \
  surface.tests.component.test_custody_capsule
```

The same regression command with `-O` after `-B` also passed. New feature native
commands are not ready: finish the independent harness after user continuation.
Sub-agents are optional; work serially if unavailable. Project MCP is only a
transport for authorized coordination; use the private machine instructions for
a configured connector or fallback. Do not invent access or resume monitoring
while paused. Never embed credentials in commands or shared files.

## 11. Gotchas

- Count preflight runs before linking and again in Checked. Preserve actual
  linked declaration authority; fixing only one call is insufficient.
- Source public retained-edit helpers remain `surface_only`; they do not grant
  native owning exports or private Core constructor access.
- The allocator observer checks movement/free/sentinel behavior but does not
  print pointer IDs, call counts or intermediate prefixes. Do not claim them.
- The new packet's expected diagnostics and histories are unrun. Its no-count
  nominal S_TYPE neighbor is distinct from the count profile's two-family
  S_RESOURCE refusal; preserve diagnostic precedence explicitly.
- Existing feature-recovery ledger blanket “not-started/no token study” text is
  stale. Use the current specification and implementation list for bounded
  capabilities; do not turn the list into a completion percentage.
- Normal regression discovery tests edited code. Exact source/helper pinning is
  retained only in explicit qualification mode. Keep data oracles independent.
- FileStore reports fsync uncertainty as error metadata, not always an exception
  object. Published bytes can remain when no successful response is returned.
- Root numeric frontend and Surface are separate entrypoints. Surface's bounded
  connection to Core is real; it is not full-language integration.

## 12. Open decisions for the user

**The pause was lifted by the user on November 12.** No new permission is
needed for the selected work. No new technical
question needs the user's answer before preparing the already selected #330 work
after continuation. Production syntax/defaults, broader integrations and the
application/cost gates remain open engineering decisions, not completed promises.
