# Vive Surface handover

**Active — November 13, 2026 (UTC).** Continue autonomously on `main`; no pause.
Read `AGENTS.md`, `.local/LOCAL_AGENTS.md` when present, and
[surface/STATE.md](surface/STATE.md). Checkout: `/home/shahzad/~~/vive` (literal
tildes). Small Conventional Commits, independent answers and real full-flow
checks remain required. Do not leave long mixed changes waiting for one dump.

## Current work: direct statement comparisons (#386)

Implementation `8a5a4a51a` removes ordinary scalar comparison Bool joins only in
if/while conditions. Operands still run once, left to right, through all existing
checks. No arithmetic, domain, byte, propagation or cleanup guard is removed.
Frozen Source/contract/35 independent answers: `30936c3df`. See the
[condition guide](surface/tests/control-flow/direct-conditions/README.md).

First actual runtime exits 0/report passes: 163 commands, 70 Reference /
140 native observations, both call routes/GCC O0/O3 and twenty normal emissions.
Final words, bytes, canaries, Err0 and partial-write traps match. Forty executables
retired: 625,936 logical / 655,360 allocated bytes; no Rust outputs. Producing base
`30936c3df` plus captured compiler/test files is not clean-commit provenance.

Fifteen focused methods pass normal/-O and 81 unit tests pass. Ten APIs are exact;
twenty generated Core controls shrink from 18,078 to 15,784 bytes and 1,273 to
1,053 lines. This measures generated text, not native bytes or runtime speed.
The initial new shape assertion missed an existing empty-else jump; its twelve
failures remain separate. Only that test bound changed. Paired D148/C159 checks
pass; existing public/Core contracts and reviewed lock stay unchanged.

No runtime/HEAD guard remains. Publish the focused checkpoint, retain raw
receipts and ask Jeff to remeasure real apps. This removes one trip obstruction;
affine streams, successful-lap proofs and bulk-copy admission remain separate
Core work. Broader language/resources/concurrency/deployment and whole-agent
token gates stay open. #385 is closed with Linux/Darwin evidence in its guide.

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
