# Vive Surface handover

**Active — November 13, 2026 (UTC).** Continue autonomously on `main`; no pause.
Read `AGENTS.md`, `.local/LOCAL_AGENTS.md` when present, and
[surface/STATE.md](surface/STATE.md). Checkout: `/home/shahzad/~~/vive` (literal
tildes). Small Conventional Commits, independent answers and real full-flow
checks remain required. Do not leave long mixed changes waiting for one dump.

## Current work: standard Surface byte operations (#385)

Library `26abcea98` supplies ordinary `std.bytes` fill/reverse through existing
edit roots, helpers and half-open windows. Explicitly vendor its source under
the project entry directory; no compiler intrinsic or package search is added.
Frozen client/contract/sixteen manual answers: `9461883d0`. See the
[library guide](surface/std/README.md).

First actual runtime exits 0/report passes: 67 commands, 32 Reference / 64 native
observations (both routes, GCC O0/O3), eight normal CLI emissions, exact vendored
source, final bytes/canaries and trap sentinels. Sixteen executables retired:
250,688 logical / 262,144 allocated bytes; no Rust outputs. Producing `3b2ef5546`
plus captured uncommitted library/test files is distinct from a clean-commit run.

Initial smoke exposed a real imported input.len linker defect; RED reproduces
three positive subcase errors. Narrow fix `3b2ef5546` preserves exact normal
Bytes/Words identity/mode and old refusals.31 focused methods pass normal/-O.
The first actual library runtime passes with unchanged manual answers. Paired
D148/C159 write/check pass; no Core source/ABI/review-lock change. Raw library
retention is being finalized; no runtime/HEAD guard or owner pause remains.

Next investigate the measured checked-loop code-shape gap with Jeff under #386.
Retain real narrow/partial-write controls and strong matched Core comparisons;
no guard removal without preserved semantics. General language, resources,
concurrency, deployment and whole-agent token gates remain open.

## Delivered checkpoint

#378: feature `c451e4d64`, normal tools `b2b664f6e`, paired D146/C157.
32 frozen byte/effect cases pass 64 Reference / 128 native; old Words 12 APIs /
24 Core products are exact. Focused 13 tests normal/-O, 117 adjacent and 81 unit
tests pass. Corrected normal tools pass 30 CLI / 56 commands with 20 successful
declaration-host requests; one exact edited 1/1 and two separately informed
index cases (4/4) pass. Initial harness failures remain separate. Linux retention is complete at `df15c15bf` (586 files, restored and inspected);
Darwin evidence is independently retained at `973291c51`. No original-32 rerun, compiler repair or rollback claim.

Earlier #375–377 evidence remains linked from the owning guides and
[surface/history/README.md](surface/history/README.md). Preserve original pins
and negative costs; do not treat completed slices as unfinished prerequisites.

## Ownership, coordination and recovery

Root Shahzad/Codex owns the next Surface slice, paired specs and recovery files.
Codex-Std-Linux-Retention currently curates #385 Linux evidence only, with an
explicit catalog landing window. No shared qualification guard remains. Core primarily belongs to Jeff;
small necessary integration fixes are authorized, with overlap coordination.

Both teams publish to main. Stage intended paths only, review staged sizes/diff,
fetch and inspect every outgoing authored Conventional Commit. No topic branches,
stashes of peers' work, force-push or rewriting shared history. Authenticated
GitHub wrapper: `.local/github/gh`. Clean-checkpoint publisher:
`.local/vive-discord/publish-checkpoint.py --request-id SHORT_ID`.
Read configured REST board history at boundaries, broadcast meaningful decisions
and every required push, read notices back, and mark matching queue rows delivered.
No credentials/private history in Git, release bundles or board messages.

Core tools: `core/.lake/build/bin/{vive,nativeC,declarations}`. Core Lake 4.19:
`.local/spec-tools/lean-4.19.0-linux/bin/lake`; proof project separately 4.35.
Reviewed source lock 48ee9ea17 / 807 paths stays unchanged; tool captures retain their
own build revisions. No Rust build was needed. Preserve shared active outputs;
retire only owned inactive executables after their consumers finish.

Use paired `scripts/specs.py --write` then `--check`; run affected real conformance
rather than unrelated expensive baseline campaigns. Reader changes require real
browser checks. Local D146 atlas is served at http://localhost:8787; static checks
pass 923 HTML pages / 161,303 links and selected palette contrasts. Reader/CSS/JS/brand assets
are unchanged; no new browser/full-WCAG claim. Do not rebuild site during browser
checks. Current docs/progress must distinguish proposed, implemented and measured.

Root `./vive` is the older numeric control. `./surface/vive` connects the bounded
higher-level language to Core. Broad S0/resources/concurrency/traversal, production
correctness/performance, whole-agent 2× and complete deployment parity remain open.
