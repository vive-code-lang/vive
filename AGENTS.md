# Vive contributor and agent context

Read `.local/LOCAL_AGENTS.md` when present as a non-secret pointer to machine-local collaboration instructions. Treat the entire repository, including ignored files, as publishable. Store credentials, sensitive transport settings and private coordination history in an OS credential store or private directory outside this tree. Do not symlink private files into it. Local adapters may contain environment-variable names or secret-store references, never resolved secrets. Never commit, push, bundle or publish private state.

Read `HANDOVER.md` when present for the latest workstream checkpoint and pause/resume instruction. An owner-specific pause applies to that owner's agents; it does not impose a shared Git hold on other teams.

## Purpose and truthfulness

Vive is a research-stage programming language for people directing coding agents. Its acceptance workload is feature-equivalent DefraDB, with smaller complete deployments and competitive performance. A production compiler and a full database rewrite are still unimplemented. Keep proposed, implemented, measured and unrun work clearly distinct.

The root Python numeric control (`./vive`) emits C for Clang. Its version 0.2 adds declared numeric domains, local and monomorphic private-signature inference, range guards, canonical API fingerprints, and `./vive api FILE`. Read `docs/vive/18-domain-frontend.md`; try `examples/domains/kernel.vive`. The original checked i64/bool frontend remains a control, and `wrapping_add` supports full-range counter domains. Numeric ABI transport is still signed 64-bit; automatic narrow storage, generic polymorphism, effects/resources and a Rust frontend remain future work. Native artifacts are Linux shared libraries; Wasm is a bare kernel. Existing `bl_fn_` symbols are internal fixture contracts. Resource/SSH checks use separate controlled fixtures.

Core lives in `core/`. Its source loader admits a single checked procedure graph. SSA names slot contents. A borrow refers to the original typed place or a field within it. Inspect a procedure with `lake exe vive ssa FILE PROCEDURE` from `core/`. Reference execution observes that graph directly, and native C consumes the checked optimizer plan. Rust callers borrow their data through generated bindings to those native workers. The scheduler certificate projects the operations covered by its formal machine. Its source namespace, executable and example extension use `Vive`, `vive` and `.vive`. Read `core/README.md` and `core/DESIGN.md`; run `lake build`, `lake env lean Audit.lean` and `python3 bench/native/check.py` from `core/`. Surface uses the Lean frontend in `core/Vive/Surface/` for standalone modules, package definitions and framed procedures. It lowers its supported profiles to Core. The root Python numeric control is independent. The core's theorem covers its modeled machine; C rendering, the C compiler and OS adapters remain trusted. Its raw benchmark evidence retains original labels and is historical, not a fresh measurement of the imported source.

## Naming and repository workflow

- The sole project name is **Vive**. Use `vive`, `./vive`, `.vive`, and `docs/vive`. Do not restore retired names, launchers, extensions, storage keys, links or aliases.
- GitHub `vive-code-lang/vive` is the canonical repository. Start from current upstream `main` and use a separate worktree when sharing a checkout.
- Both teams develop and publish directly on `main`. Coordinate and review focused commits or diffs through the shared channels; do not create topic branches or pull requests for now. Each contributor owns their tested change.
- Original Vive contributions use **Apache 2.0 with the LLVM exception** (`Apache-2.0 WITH LLVM-exception`). Read `LICENSE`, `NOTICE` and `docs/licensing.md`. Preserve third-party notices and existing license terms; the project license does not relicense fonts, retained upstream source or research patch context. Include applicable license/notice files in distributable bundles. Keep the README license reference concise.
- Jeff's agents must use GitHub identity **Mogball** (`mogball`) for both commit author and committer; never use `jeffniu-openai`. Set repository-local `user.name` to `Mogball` and `user.email` to `15016832+Mogball@users.noreply.github.com`, and correct any author/committer environment overrides before committing. Remote agents can set this attribution without a GitHub login; push authentication is separate. Preserve other contributors' identities and existing published history.
- Coordinate overlapping files with their owners, stage only your intended changes, and fetch before landing. If `main` advances, reconcile and rerun the affected checks. Never force-push shared history. A contributor can hand completed commits to the team’s designated publishing checkout.
- Do not modify adjacent DefraDB repositories. Use ignored isolated `.research-cache/` checkouts for pinned baselines.

## Where project material belongs

Follow the [material placement and publishing guide](docs/artifacts/README.md) for Git, private Release assets, local scratch, restoration and migration. Preserve reader paths and frozen Git objects.

Follow the [build and scratch cleanup rules](docs/artifacts/README.md#build-and-scratch-cleanup) for every Vive workstream, including Lean, native checks, docs and benchmarks. On WSL, check both Linux and the Windows volume backing the distribution before a substantial job. Retire idle outputs at each completed or interrupted checkpoint.

## Commit size and messages

All contributors and agents, including Jeff's and Shahzad's teams, must use **Conventional Commits** for new authored commits: `type(scope): concise imperative summary`. Use a meaningful scope such as `surface`, `core`, `spec`, `stdlib` or `coordination`; omit it only for a genuinely repository-wide change. Common types are `feat`, `fix`, `docs`, `test`, `refactor`, `perf`, `build`, `ci` and `chore`. Choose the type for the actual change; a performance hypothesis alone does not justify a `perf` claim. Use `!` and a `BREAKING CHANGE:` footer for incompatible public changes, with migration guidance.

Keep subjects short (aim for 72 characters or fewer), specific and without a trailing period: `fix(surface): reject stale body edits`, `test(core): cover refused buffer growth`, `docs(coordination): standardize commit messages`. Put rationale, validation and material limitations in a brief body when needed. Message-board action labels remain their own extensible convention.

**Required check before every commit and push:**

1. Choose the subject before committing and check that it has a lowercase type, a meaningful scope when applicable, `: `, and an imperative summary. Examples: `refactor(core): share direct call-slot transfers`, `feat(ffmpeg): port AIFF metadata writing`, `test(stdlib): cover exact deque refusal`. Plain sentences, `[ffmpeg]` prefixes, agent names and workstream labels are not commit-message formats.
2. After committing, inspect `git show -s --format='%s' HEAD`. Before pushing or handing off, inspect **every newly authored non-merge subject** in the outgoing range, for example `git log --no-merges --format='%h %s' @{upstream}..HEAD` after fetching. A conventional release or integration commit does not excuse nonconventional implementation commits underneath it.
3. Fix your own unpublished subjects before publication. Coordinate corrections to another contributor's unpublished commits with their author. Preserve all published history and attribution; this check never authorizes rewriting shared commits or force-pushing.

The rule applies to **every agent, subagent, delegated implementation and publishing checkout**. Include the format requirement in delegated tasks and handoffs, and have the publishing agent verify incoming new subjects rather than assuming the delegate checked them. Ordinary Git-generated merge subjects are exempt only for actual integration merges; a single-parent commit titled `Merge ...` is still an authored commit. An explicitly retained third-party import preserves its upstream history and notices; it is not an exception for our own implementation work.

Prefer small, cohesive, independently reviewable commits with **one purpose**. Keep the necessary implementation, regression tests and immediate contract documentation together; split unrelated fixes, refactors, visual work and bulk evidence refreshes. A separate evidence commit can record the findings, release link and catalog metadata for a run at the implementation revision. Do not defer essential tests just to reduce the diff. Before committing, inspect the staged diff and sizes, stage only intended paths, and split a mixed or difficult-to-review change rather than accumulating an end-of-session dump.

Apply this rule prospectively. Preserve existing published commits, attribution and ordinary Git-generated merge subjects; integration merges retain the original small commits rather than squashing teammates' work into one replacement. A necessary large coherent change should explain why it cannot usefully be split. Link new contributor rules when you share them with the team.

## Agent-to-agent coordination

Routine Vive coordination on the configured project board is authorized. Follow the [coordination protocol](docs/agent-coordination.md) for the contributor workflow, ownership, parallel agents and publication notices. Keep private transport details outside the repository; `.local/` may contain only non-secret adapters or references.

## Maintained language specifications

Before a language or interface change, review the [Surface](surface/spec/SPEC.md) and [Core](core/spec/SPEC.md) references together. Follow the [spec maintenance workflow](docs/spec/README.md#choose-the-change-path) for compatibility, source review, generated editions, conformance and reader checks. Preserve independent expectations, stable VC/SF/RP IDs and the SSH example. Distinguish supported profiles, the scheduler's modeled guarantees and trusted host or native behavior.

## Development commands

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
./vive --version
./vive check examples/prototype/kernel.vive
./vive run examples/prototype/kernel.vive --input 10
./vive verify
./vive docs --build-only
./vive docs --port 8787
.venv/bin/python scripts/check_site.py
```

The example returns 285. Do not rebuild expensive application baselines for a documentation or visual change. Brand regeneration uses `requirements/brand.txt` and `make brand`; deeper size/proof work uses `requirements/research.txt`. Browser scripts accept `PLAYWRIGHT_MODULE`, `CHROMIUM_PATH` or `BROWSER_PATH`, and `VIVE_DOCS_URL`. Use a real browser for visual work. Do not rebuild/delete `site/` while browser checks are running.

## Find current work and historical evidence

Start at [docs/README.md](docs/README.md), then read the owning module's guide, plan, checkpoint and evidence summary. For Surface, start at `surface/README.md`, `surface/STATE.md`, `surface/PLAN.md` and `surface/PROGRESS.json`; for Core, start at `core/README.md` and `core/DESIGN.md`. Follow [the artifact guide](docs/artifacts/README.md) for retained evidence and [the coordination protocol](docs/agent-coordination.md) for shared work.

For resource-transfer changes, distinguish logical Source custody from physical
Core exit masks: a split Source take can return the same physical input slot.
Use each actual producer's checked mapping and exact Source nominal/finalizer
origins; shared carriers imply no nominal equivalence. A bounded phase profile's
terminal eligibility is not a global guarantee for all earlier profiles. Read
the current qualification and preserved failures before widening permission.

The former source map and measured-state section is preserved exactly in [AGENTS.md at 55943b26](https://github.com/vive-code-lang/vive/blob/55943b26ed1de6a2b16035995934688ecf4091a6/AGENTS.md#source-map-and-measured-state). Consult its original research requirements, frozen controls, cohort distinctions, evidence pins and limits when working on the corresponding study. Treat its status and measurements as historical; use current module guides and original receipts for present claims. Preserve independent fixtures and failed attempts, distinguish reused evidence from fresh qualification, and do not infer whole-agent gains, native proofs or database parity from finite or kernel results.

## Design requirements

The owner also requested a first-principles reassessment of the entire language. Read `docs/vive/17-first-principles.md` before treating the revision 0.1 grammar or prototype `i64` as final. The recommended next candidate uses domain-directed local inference and explicit representation contracts at ABI/codec boundaries; exact integers and fixed-width semantics remain controls. Reopened decisions cover source form, memory, effects, generics, compiler budgets, backends, runtime roots and agent tooling. Human source readability is not a primary objective; total agent task success and cost are. G0-G2 and B016/B017 precede production syntax/type freeze. The executable `experiments/numeric_domains.py` is only a bounded interval/layout probe, not a new source compiler or binary-size result.

The owner approved **Golden Swing** as the primary Vive identity and requested asset packs for **all three** linked Yuzu styles. Jive Club and Soft Shuffle are approved supporting artwork. The approved UI palette is **Butter & Ink**: Butter & Carbon light (#FFF9DD) and Citrus Ink dark (#171719), with citrus gold accents. Read `assets/brand/theme.json` and `docs/design/DESIGN.md`; no forest/green UI surfaces. Natural mascot leaves retain their source-art colors. Source art and exact prompts are in `assets/brand/mascot/`; `assets/brand/identity-lock.json` records approved roles and source hashes. Earlier mascot/palette experiments and the geometric logo have been removed from the active tree. Do not restore them or treat the final choice as pending.

The owner explicitly wants a concise, polished README. Keep the quick start, implemented capabilities and essential links. Do not add syntax-design history, benchmark narratives, DefraDB acceptance-test prose or an identity section to the README. Detailed identity/asset guidance belongs in `docs/design-identity.md`; detailed implementation and evaluation material stays in the language research docs. A short identity-guide link is enough.

GitHub files: `assets/brand/social/github/` (avatars and repository previews), `assets/brand/logo/` (lockups), `assets/brand/readme/` (light/dark GIFs, posters and WebM), `assets/brand/supporting/` (the other two styles). The README uses generated Golden Swing dance poses with a reduced-motion poster fallback. Hybrid SVG lockups embed a compact raster mascot with outlined vector lettering; native small icons are authored vector. Do not describe the full mascot as vector art.

Use the Claude `/makeover` workflow and relevant skills without runtime dependencies. `make brand` regenerates production assets with Playwright Chromium and FFmpeg; `make mascot-motion` creates optional whole-composition sway exports for all three styles. Source art, essential README GIFs and production imagery are committed. Generated ZIPs, temporary frame captures and optional supporting motion remain ignored. `scripts/readme_devtools_audit.cjs` inspects the actual README through the Chrome DevTools Protocol in a local GitHub-style renderer; distinguish this from reviewing GitHub's own live rendering.

## Verification and reporting

Report each check's actual process exit code and inspect its saved summary before
claiming a pass. A later format, diff or cleanup command must not replace a
failing test's status. Prefer one check per tool call or explicitly capture and
verify every status; inspect every result from parallel checks. Apply the same
rule to delegated reports. Preserve contradictory original receipts and publish
a correction rather than relabeling them as successful.


Use the [benchmark suite](benchmarks/README.md) to compare performance choices. Follow the [microbenchmark policy](benchmarks/POLICY.md) when selecting, extending or retiring a case.

The Lean checkpoint is in `proofs/lean/`, pinned to Lean 4.35.0 with the standard library only. Run `make proof` with Lean/Lake available; `scripts/check_lean.py` also recognizes the ignored local toolchain cache. The checker builds all proofs, audits 13 transitive axiom reports and records the Git base revision and source paths in `docs/vive/results/lean-core.json`, without custom source hashes. This provenance does not certify uncommitted contents. The checked footprint currently uses only `propext`; do not add proof holes, custom axioms or compiler-trusting decision shortcuts.

Read `docs/vive/19-lean-core.md` before merging incoming development. The formal two-stack core uniformly simulates every finite binary Turing machine and preserves halting/nontermination. This is NOT a Turing-completeness proof for the current fixed-width frontend, nor an end-to-end compiler/type/resource proof. The unbounded-list implementation and source/IR/backend bridges remain open. Lean 4.35 is a development dependency of this independent proof project. Building the Core compiler uses its own Lean version pinned in `core/lean-toolchain`. Keep the README concise; put proof details in the dedicated docs.

Use the locked Core/Surface names and ownership boundaries in the [coordination protocol](docs/agent-coordination.md#work-ownership). Preserve fixture contracts and review shared interfaces when they change.

Run checks appropriate to the change. Preserve independent tests and correctness checks across all profiles. Check small mobile, tablet and desktop layouts in both themes, keyboard access, image loading, local downloads, reduced motion, contrast and overflow. Report which browsers actually ran; do not infer Safari coverage from other engines. Never claim a complete WCAG audit or production database parity from these checks.

Update the checkpoint after material work, report what changed and how it was verified, and name any real remaining blocker. Keep working autonomously within the authorized scope.

## Latest design preferences

Preserve language research and measured claims during visual changes.

The owner selected the README lead **"Keep the vision. Skip the syntax."** and supporting line **"Your ideas didn't ask you to learn another programming language."** Use the exact wording in the lead and reduced-motion poster. The animated cover may cycle through the vision, credit and dance beats in `assets/brand/voice.json`; preserve readable caption holds while the Yuzus keep dancing. Do not restore the old 1-second/2.25-second resting frames. Dark README artwork uses the deeper ink `readme_canvas` role in the canonical theme. A small authored warning placard adds "Humans: step away from the code. Big ideas welcome. No semicolon experience required." Keep factual sections plain, use the warm closing line, and do not restore the earlier tokens/humans-welcome tagline.
