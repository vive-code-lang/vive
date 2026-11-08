# HANDOVER — Vive Surface

Written November 8, 2026. Vive is an agent-oriented research language with a
higher-level Surface frontend and a Lean-checked systems Core. This document
lets another agent resume the unfinished Surface work without this conversation.

## 1. What this is

**PAUSED at the user's request. Do not resume development or monitoring until
the user explicitly asks to continue.** This applies to Shahzad's agents; other
teams follow their own owners. There is no shared Git qualification hold.

The repository is `/home/shahzad/~~/vive`; the two literal tildes are part of the
directory name. Use this root as the working directory for commands below.

## 2. Goal and governing instructions

The user wants a compact language for agents, fast compilation/execution and
smaller complete deployments without lost features or safety guarantees.
The user specified: “2x token efficiency is minimum target, you are expected to
go above and beyond that.” Independent behavior tests and actual Surface → Core
→ native tests are essential. Broad production-language completion remains open.

The latest instruction supersedes earlier continuous-autonomy instructions:

> Our tokens are finishing so pause at the next clean checkpoint until I ask you to continue,  and use the clause /handover skill to update handover documents for future agents

The user also questioned delays. Reduce serial research/audit/evidence overhead,
batch routine documentation, and prioritize usable language features. Preserve
required independent tests and shared semantic checks.

## 3. Hard constraints

- Stay paused until explicit continuation; an older “continue autonomously”
  instruction does not authorize resumption. Read this section first.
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

VERIFIED means checked during this handover invocation. RECORDED means retained
project evidence was read but the underlying campaign was not rerun.

| Workstream | State | Provenance |
| --- | --- | --- |
| Implementation checkpoint | `b7fb1af5244e62de4bea559049e8ae4617756ad7`, private historical capsules | VERIFIED in Git |
| Next feature inputs | `e82c65bd2847c635c6aabcec45a7406554c59aa2`, frozen opaque-helper count cases | VERIFIED files/JSON/integrity; no language execution |
| Focused regression group | 130 tests per Python mode, no skips | VERIFIED fresh handover runs |
| Paired specifications | 20 contracts, 42 feature mappings, 24 resource profiles, 807 reviewed sources, 8 grammar examples | VERIFIED static check |
| Capsule behavior | Original nine independent methods plus three post-review methods; 64 labeled records, including 56 refusals per mode | RECORDED guarded runs; current methods included in fresh regression |
| Language coverage | 38 implemented/experimental Surface list entries; S0 complete, S1/S2 partial, S3–S7 acceptance gates open | VERIFIED ledger contents, not a percentage of language completion |
| Scalar/native qualification | 391 cases and 782 native observations | RECORDED historical qualification, not rerun for handover |
| Core cache | Approximately 2.0 GiB Lean build cache retained | VERIFIED disk measurement; shared cache, do not delete blindly |

Expected final Git state is clean `main`, synchronized with `origin/main` after
the handover documentation commit. That commit follows the implementation and
case commits above; inspect Git for its hash rather than treating either as HEAD.
No Core/native/proof rebuild or full-language performance study was run here.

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
  Its inputs are saved; the compiler implementation has not started.

## 6. In flight

No active work remains on this team. Sub-agents completed or stopped; the
read-only Discord watcher was stopped at the user's pause request. No recurring
monitoring job was created. Session agent handles are not resume prerequisites.

The frozen count packet is incomplete development work, not a running task:
source/diagnostic validation, the test harness and all Core/Reference/native
execution remain pending. No implementation GO was issued.

## 7. Next step and remaining roadmap

**First: wait for the user's explicit continuation.** After it arrives, inspect
Git and read `/home/shahzad/~~/vive/surface/tests/collections/counted/modules/CHECKPOINT.md`.
Read relevant project-board history before touching shared interfaces.

Then:

1. Finish independent fixture/harness and diagnostic validation for #330.
   Preserve the original Source and expected outcomes; document any genuine
   fixture defect rather than adapting expectations to new compiler output.
2. Implement the narrow admission extension in the count/module/checking code.
   Existing count loops and opaque modules work separately. Permit the loop
   initially only in an ordinary retained-edit helper defined by the sole opaque
   resource module, using one checked provider. Preserve old standalone rules.
3. Preserve complete parsed module authority through linking. The current Linked
   object loses public/import information and Checked repeats preflight. Rebuild
   groups from actual linked functions and qualified declarations, validate full
   partitions without omissions, and rerun structural checks. A cached approval
   boolean or deleting the first rejection is insufficient.
4. Test actual Source → checked Core → Reference/native behavior: zero trips,
   successful fill, refusal prefixes/error zero, modeled traps/cleanup and captured
   endpoints. Preserve private-binding visibility, owner identity, immutable
   indices, unused-body checks and existing profile exclusions.
5. Review both specs and compatibility mappings for S-ITER-002/S-MODULE-005 and
   VC-002/004/012. No Core instruction/ABI change is expected; do not refresh
   the Core source lock without an actual reviewed interface change.
6. Continue useful S1/S2 language composition. Later gates cover held-out token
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

**Blocking: explicit permission to resume after this pause.** Until then do no
development, research, monitoring or automated continuation. No new technical
question needs the user's answer before preparing the already selected #330 work
after continuation. Production syntax/defaults, broader integrations and the
application/cost gates remain open engineering decisions, not completed promises.
