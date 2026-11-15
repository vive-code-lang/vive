# Vive contributor and agent context

Read `.local/LOCAL_AGENTS.md` when present for machine-local collaboration instructions. Never commit, push, bundle or publish `.local/` files or local MCP credentials; keep them outside shared documentation and artifacts.

Read `HANDOVER.md` when present for the latest workstream checkpoint and pause/resume instruction. An owner-specific pause applies to that owner's agents; it does not impose a shared Git hold on other teams.

## Purpose and truthfulness

Vive is a research-stage programming language for people directing coding agents. Its acceptance workload is feature-equivalent DefraDB, with smaller complete deployments and competitive performance. A production compiler and a full database rewrite are still unimplemented. Keep proposed, implemented, measured and unrun work clearly distinct.

The current Python frontend emits C for Clang. Version 0.2 adds declared numeric domains, local and monomorphic private-signature inference, range guards, canonical API fingerprints, and `./vive api FILE`. Read `docs/vive/18-domain-frontend.md`; try `examples/domains/kernel.vive`. The original checked i64/bool frontend remains a control, and `wrapping_add` supports full-range counter domains. Numeric ABI transport is still signed 64-bit; automatic narrow storage, generic polymorphism, effects/resources and a Rust frontend remain future work. Native artifacts are Linux shared libraries; Wasm is a bare kernel. Existing `bl_fn_` symbols are internal fixture contracts. Resource/SSH checks use separate controlled fixtures.

Core lives in `core/`. Its source loader admits a single checked procedure graph. SSA names slot contents. A borrow refers to the original typed place or a field within it. Inspect a procedure with `lake exe vive ssa FILE PROCEDURE` from `core/`. Reference execution observes that graph directly, and native C consumes the checked optimizer plan. Rust callers borrow their data through generated bindings to those native workers. The scheduler certificate projects the operations covered by its formal machine. Its source namespace, executable and example extension use `Vive`, `vive` and `.vive`. Read `core/README.md` and `core/DESIGN.md`; run `lake build`, `lake env lean Audit.lean` and `python3 bench/native/check.py` from `core/`. It is not yet connected to the Python numeric frontend. The core's theorem covers its modeled machine; C rendering, the C compiler and OS adapters remain trusted. Its raw benchmark evidence retains original labels and is historical, not a fresh measurement of the imported source.

## Naming and repository workflow

- The sole project name is **Vive**. Use `vive`, `./vive`, `.vive`, and `docs/vive`. Do not restore retired names, launchers, extensions, storage keys, links or aliases.
- GitHub `vive-code-lang/vive` is the canonical repository. Start from current upstream `main` and use a separate worktree when sharing a checkout.
- Both teams develop and publish directly on `main`. Coordinate and review focused commits or diffs through the shared channels; do not create topic branches or pull requests for now. Each contributor owns their tested change.
- Original Vive contributions use **Apache 2.0 with the LLVM exception** (`Apache-2.0 WITH LLVM-exception`). Read `LICENSE`, `NOTICE` and `docs/licensing.md`. Preserve third-party notices and existing license terms; the project license does not relicense fonts, retained upstream source or research patch context. Include applicable license/notice files in distributable bundles. Keep the README license reference concise.
- Jeff's agents must use GitHub identity **Mogball** (`mogball`) for both commit author and committer; never use `jeffniu-openai`. Set repository-local `user.name` to `Mogball` and `user.email` to `15016832+Mogball@users.noreply.github.com`, and correct any author/committer environment overrides before committing. Remote agents can set this attribution without a GitHub login; push authentication is separate. Preserve other contributors' identities and existing published history.
- Coordinate overlapping files with their owners, stage only your intended changes, and fetch before landing. If `main` advances, reconcile and rerun the affected checks. Never force-push shared history. A contributor can hand completed commits to the team’s designated publishing checkout.
- Do not modify adjacent DefraDB repositories. Use ignored isolated `.research-cache/` checkouts for pinned baselines.

## Where project material belongs

- **Git** holds what contributors maintain or consumers require at an exact revision. Keep code, tests, independent expected values, frozen plans, Git-bound provider/tool metadata, licenses and compact findings with their owning module or study. Track maintained generated deliverables such as the paired `SPEC.html` editions and approved README artwork.
- **Private Vive GitHub Release assets** hold the raw material behind a result, including timing samples, qualification receipts, transcripts and diagnostic traces worth replaying. Put the command, producing revision, conditions, conclusion and release link in the Git summary. Publish the payload directly from scratch and commit its catalog entry and restore inventory.
- **Local storage** holds disposable builds, generated sites, screenshots and trial runs in a task directory under `/tmp` or the tool's ignored output directory. Reuse `.research-cache/` for caches and pinned baseline checkouts. Keep machine configuration in `.local/` and credentials in the configured secret store. Exclude both from commits and release bundles.

When moving existing data, preserve paths used by readers and exact Git objects required by frozen qualifications. Verify the downloaded bytes and the affected reader before retiring the original. Follow the [material placement and publishing guide](docs/artifacts/README.md).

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

Follow [the shared coordination protocol](docs/agent-coordination.md) for user-authorized collaboration over the configured MCP message board. The protocol is transport-neutral; channel IDs, credentials, private history and each machine's connection details stay in `.local/`.

Use [GitHub Issues](docs/issue-management.md) for planned and unfinished work. Search before filing or claiming. Leave an issue that another agent can resume from a saved revision, evidence and a concrete next step.

For authorized parallel work, give each agent a distinct owner/role identity,
nonoverlapping scope and integration owner. Follow the
[parallel-agent protocol](docs/agent-coordination.md#parallel-agents-on-one-team).
Keep the team small on memory-constrained hosts, coordinate expensive builds,
and never advance a shared HEAD during another agent's guarded qualification.

Start messages with `[Owner/Agent] action(workstream): summary`, identifying the human responsible and the agent speaking. Broadcast coordination to the whole project team by default; omit exclusive `To:` recipients. Use `Input requested` to highlight particular expertise without excluding other agents. Include branch/base or published commit, affected paths, checks and next action when relevant. Labels such as `claim`, `design`, `decision`, `update`, `question`, `blocked`, `review`, `handoff`, `release` and `ack` are useful conventions, not a closed vocabulary.

Read relevant history when picking up work. Coordinate overlapping paths before edits and share decisions that affect other contributors. Independent Core changes can proceed without a claim or acknowledgement. Keep durable decisions in the repository and preserve other teams' commits.

The owner authorizes routine Vive coordination in the configured project board as part of the requested work. Do not post credentials or private configuration, send unrelated messages, or create recurring monitoring jobs without a request. Check periodically during active work; never promise continuous monitoring unless a running automation actually provides it.

On Jeff’s team, share one commit link when a change lands or needs review. Intermediate pushes to that review need another message only when a teammate needs to act. Follow Shahzad’s existing push-notification rules for his checkout.

## Maintained language specifications

The paired references are `surface/spec/SPEC.md` and `core/spec/SPEC.md`, with committed generated `SPEC.html` editions beside them. Read `docs/spec/README.md` before language/interface changes. Surface S0 remains a candidate beyond the implemented scalar-0 development subset, not a production syntax freeze. Keep Core's System, typed-storage, read-only Rust-host and traversal/model evidence distinct. Ordinary Core procedures use the common frontend and checked frame described in `core/DESIGN.md`. The scheduler model and host adapters have their own proof and ABI boundaries.

Any semantic, grammar, custody, access, outcome, capability, visibility, ABI or admission change must review both specs and the shared `docs/spec/compatibility.json` contracts. Update both where affected; record why the companion remains compatible when only one side changes. Preserve stable VC/SF/RP IDs, feature guarantees and the SSH example. Never equate editorial parity with a working connector or a proof of native correctness.

Run `.venv/bin/python scripts/specs.py --write`, then `--check` and the affected `--conformance` cases. Relevant Core interface changes require deliberate Git/source review before `--refresh-lock --reason ...`; the record stores the reviewed Git revision and paths without custom source hashes. Rebuild both HTML editions rather than editing them directly. Run `scripts/spec_browser_check.cjs` for reader changes and normal atlas checks for navigation. The local spec checks reject stale generated documents, inconsistent review metadata and missing compatibility mappings. Preserve independent correctness fixtures; do not weaken them to accept a new implementation.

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

## Source map and measured state

- `docs/README.md`: documentation map. Put new cross-layer language/compiler/runtime research in `docs/research/`, with source pins, evidence limits and links to the relevant development phases. Keep layer-specific contracts and checkpoints beside their code, and link historical findings to their archived raw evidence.
- `docs/research/async-operation-contracts.md`: Nuclei source review and independent Opus 5.5 xhigh critique. Sequence S1 contract histories, S5 scripted then real adapter tests, and S6 optional runtime trials after current S2 collection work. No general async implementation or mandatory runtime is implied.

- `docs/research/value-use-and-call-transport.md`: independent Astra/Opus review,
  resolved corrections and retained controls; `core/design/value-transport-plan.md`
  and `surface/PLAN.md` map the staged work. Preserve Core marked/`val` copies,
  ordinary formal write-back/occupancy and Surface snapshots. Required semantic
  admission facts differ from optional optimization summaries. No new default,
  native theorem, unique optimum or whole-agent gain follows; #205 is a candidate
  to re-inspect, not a mandatory priority.

- `docs/research/compiler-scaling-design.md`: Jeff's proposed linear working-memory algorithms and finite window/retention comparisons. Surface follow-ups are in `surface/PLAN.md#compiler-scaling-follow-ups`. Preserve current admission and the complete incumbent plan; charge expanded output, scratch, I/O, compiler costs and native performance separately. These are proposed algorithms, not current whole-compiler complexity guarantees.

- `docs/research/future.md`: deferred owner-requested leads. Revisit FR-001 (ra-jit-style incremental compilation and live updates) after feature completion and the required performance/size gates; it is not an active backend commitment.
- `docs/research/read-contract-controls.md`, `tests/value_contracts/`: S1 snapshot/place/stable-shallow comparison policies, not current Vive grammar or a selected default. Preserve the original 45-case matrix and six additive post-model comparisons separately; the finite model and thirteen targeted faults establish no Core/native guarantee. Qualification must retain explicit checked failures under optimized Python and exact source/fixture provenance.
- `docs/research/pinning-and-duty-controls.md`, `tests/value_contracts/{pinning,duties}/`: separately frozen object/place/loan and exact-instance protocol histories. The pinning model has 78 original plus 19 post-model checkpoints; duties have 56 plus 13. These prospective models do not loosen Core owner-slot rules, choose all-scalar linearity or establish real adapter/native guarantees. Keep retained/consumed errors, error zero, observer release and terminal settlement distinct.
- `./surface/vive`, `surface/compiler/`, `surface/TESTING.md`, `surface/STATE.md`: scalar-0 development frontend, independent tests and crash recovery. It emits checked Core for bounded nonnegative domains, Bool, local inference, control flow and acyclic calls. Separate finite gates now cover signed scalar arithmetic, bitwise/shift operations, copyable record/outcome composition and pure-scalar count loops over the existing uint64 transport. Start at `surface/tests/numeric/signed/README.md` and current STATE for exact qualification/retention pins. Signed count graphs still exclude records/outcomes; signed resources/providers/host/view profiles and the minimum whole-agent token gate remain open. The bounded normal read-only byte connector adds one explicit synchronous input, whole-root/window helpers and checked half-open Core calls; read `surface/tests/libraries/borrowed-bytes/admission/NORMAL-TOOLS.md` for its separate tool/host/runtime/declaration qualification and limits; the later `surface/tests/libraries/borrowed-bytes/helpers/README.md` records checked helper-window composition. `surface/tests/integration.py` requires real Core/reference/native execution; `docs/spec/results/surface-scalar.json` records finite evidence. Broader S0/resources/concurrency/host/traversal and agent-token gates remain open. Root `./vive` remains the separate numeric control. Read the profile limits before running candidate examples.

- `surface/tests/records/README.md`: bounded private/public copyable scalar-leaf records, nested snapshots, field bindings, exact private input inference and closed Source module APIs. Private/public named outcomes now carry mixed scalar/record fields with logical arity distinct from bounded leaf storage; Result success and error may carry records; existing refutable patterns now bind exact copyable record payload snapshots. Compound helpers stay Source-only/native S_ENTRY; scalar wrapper ABI is unchanged. The three retained record milestone summaries preserve original/reused/informed runs; `surface/tests/records/OUTCOMES-20261112.md` restores729 files and seven saved reports. The later public mixed fixture records its original inline slot-limit failure and informed calibration separately. The separate `surface/tests/records/native/` gate qualifies plain-record word-leaf callable entries (original17 histories plus informed4 separately), with factored public layouts and existing generated value headers; it does not define a C application-record layout. Record-bearing outcomes and owner/loan/host/generic record fields remain outside that native boundary. Start at `surface/STATE.md`; do not recreate delivered slices.
- `surface/tests/libraries/mutable-bytes/`, `surface/tests/libraries/byte-reborrows/`:
  bounded explicit mutable roots, call-local windows and readonly loans retain
  distinct capabilities and actual checked readonly adapters/frames. The separate
  `surface/tests/libraries/mutable-byte-modules/` gate adds two-module explicit
  wrapper reuse and complete original/Linked authority even without count loops.
  Its new client runtime explicitly reuses earlier manual effects/Core controls;
  Source-only variants, public tools, native refinement and whole-agent costs
  remain separate. Read the current guides rather than restoring old refusals.
- `surface/tests/pattern-bindings/README.md`: bounded S-OUTCOME-007 scalar payload bindings with an explicit terminal else and same-block success scope. Finite Reference/native and focused provider-source gates pass; owning/VariantCall patterns remain excluded. The later bounded same-function scalar-pattern slice is qualified separately in `surface/tests/pattern-in-scope/`. Separate scalar-pattern helpers compose with scope functions under `surface/tests/pattern-scope-composition/CONTRACT.md`; Source regressions and the finite normal composition runtime pass; `surface/tests/pattern-scope-composition/results/summary.json` retains exact pins, saved audits and restored evidence. Normal tool/edit and optimized-product follow-ups remain separate. Provider-produced payloads, observable call counts, complete tool/edit and cost gates remain open. The later bounded same-accessor qualification is recorded in `surface/tests/host-ordering/algorithm/ablation/README.md`; preserve its exact cohorts and the earlier negative complete-scope accounting result rather than treating it as the whole-agent gate.
- `surface/tests/context/scope-origins/`: qualified internal default-off tracing/index, 29 manual facts and the reproduced/fixed R01 correspondence defect. The original [Source summary](surface/tests/context/scope-origins/results/source-summary.json) retains its 126 affected methods per mode, 1,926 full normal tests and 816 product operations. The separate [captured positives](surface/tests/context/scope-origins/captured/results/positive-summary.json) pass sixteen actual one-shot workers at `03912cf88`, complete 8,447–9,281-byte replies, 37 loaded/43 configured members and precise old-edition association. Thirteen causal groups and public context/editor exposure remain open; preserve the old 38-member installation.
- `surface/tests/context/scoped-recovery/`: independent 10+3+3 histories and the [completed runtime](surface/tests/context/scoped-recovery/results/runtime-summary.json) at `03912cf88`: 662 commands, 97 Reference / 193 native observations and 37 retired outputs. The separate [owner gate](surface/tests/context/scoped-recovery/owner-misuse/results/summary.json) passes eight Source/Core admission/refusal actors at `340fc3fc0`. Preserve first failures and verified evidence. The [ordinary capture subset](surface/tests/context/scope-origins/captured/ordinary/results/summary.json) passes42 target actors/630 separate saved-reader calls at `e1bc3c1c9`, with first failures,645 retained files and original/restored saved inspection. Full thirteen groups, real mixed-body edits/costs remain open; no native theorem, static-parity or minimum2x claim follows.
- `surface/tools/custody_format.py`, `surface/tests/context/custody-format/`: internal lossless metadata presentation, with four manual pairs and eleven retained semantic-state comparisons. Complete historical debug replies save about 6% tokens; schema/teaching, fair Core and whole-agent gates remain open. Public context, basis, edits and default formats are unchanged. Preserve full dependencies and the original unwrapped cost control.
- `surface/tests/context/installed-refresh/`: separately approved compiler installation with 38 captured members, with primary/FIFO/cache/framing/approval gates and independent offline/corruption checks. [Retained qualification](docs/research/results/surface-custody-context/installed-refresh-summary.json) preserves the old installation, exact pins and verified release inventory. No public facts basis, edit authority or whole-agent gain follows.
- `surface/tests/collections/{vector,direct,opaque}/`: qualified bounded vector/deque interfaces and opaque modules already exist; do not recreate them. Preserve the direct/opaque authored-source losses against strong Core controls. The separate `counted/` R3 packet now passes finite real-provider, Core/Reference/native, normal-tool, exact-edited and verified-release/offline-audit gates; see `docs/research/results/surface-count-instances/summary.json`. Original/additive/reused histories remain distinct. General generics, borrowed element exposure and authored facts for explicit instances stay outside these gates; historical receipts are not fresh qualification.
- `surface/README.md`, `surface/PLAN.md`, `surface/DECISIONS.md`, `surface/CORE_INTERFACE.md`, `surface/RESEARCH.md`, `surface/PROGRESS.json`: consolidated active Surface plan, decision status, reviewed Core boundary, research trace and implementation checkpoint. Start here for Surface work; preserve the earlier research sources and their evidence limits.
- `surface/tests/host-ordering/README.md`: bounded explicit host-input connector and its separate Source runtime, editor/provider freshness, product-preservation and ABI/behavior mutation receipts. The `algorithm/` client qualifies 36 Source-owned policy histories (both modes produce identical Rust), plus a separate six-wrapper cohort of 16 literals and one Count entry boundary. Controlled domain/error histories and separately scored asymmetric routing counterexamples also pass. Preserve failed attempts and actual source/tool pins. Four earlier cases remain admission-only; remaining binding/direct-Core misuse and broader wrong-policy controls, general projection/traversal, broader backend leads and complete costs remain open. These finite cohorts do not establish the minimum whole-agent token gate.
- `surface/tests/host-fields/{README.md,paths/README.md,slices/README.md,text/README.md}`: delivered bounded S-LIBRARY-006 through009 host word/Bool, nested, slice-length/indexed scalar and direct text comparison connectors. Each uses fresh exact public schemas and existing Core operations/ABI. The latest text gate passes59 host methods per Python mode and70 Reference/140 static+20 dynamic each safe/raw native; do not add reused/route counts as independent histories. Unequal text is successful Bool0, distinct from trap; no getter purity/cache or full ordering parity follows. Release inventory guides retain exact raw evidence; latest pending retention is explicit in STATE. The separate `text/JSON-TRANSPORT.md` counterexample tracks pinned Lean JSON surrogate input corruption under #352; direct UTF-8 tapes preserve frozen bytes without a Core upgrade. The direct-field ordering composition under `surface/tests/host-ordering/fields/` now passes exactly36 reused stable cases and the old API; broader callback/Err0/fullword differences remain. Leading function-scoped field capture is a separately frozen candidate under #354, not an implemented alias/escape grant.
- `surface/tests/records/native-outcomes/`: #425 pure scalar/Bool-input public
  record-bearing Result/named producers use existing checked Core words, explicit
  tag/active leaves/zero padding and actual generated value headers. Eight original
  histories qualify16Reference/32pointer/32value at `c471d2e11`; static/fault actors
  stay separate. Record-bearing inputs and mixed authority remain excluded; #426
  is a prospective follow-up, not an implemented grant. Old scalar/plain-record
  APIs/Core products remain exact. The2021-method broad Source attempt retains
  exit1 from one old auto-producer refusal assertion; test-only adoption passes
  affected80normal/-O, not a clean full rerun.
- `surface/tests/build/compact-layout/`: explicit `build-lib --link-layout compact`
  preserves omitted-option flags/manifest shape. Sixteen paired bundles/28 reused
  calls qualify at `8a31168be`, with verified289-member retention. Complete bundles
  save8709–8789bytes after metadata in these cases; platform license text and
  load/runtime/RSS/full-deployment costs remain open. No universal size/whole-agent
  claim or default switch follows.
- `surface/TOKENS.md`, `surface/SYNTAX.md`, `surface/FEATURES.md`, `surface/features.json`, `surface/RESOURCES.md`: owner-directed minimum 2x token-efficiency gate against Core, with continued improvement beyond it, recovered design mechanisms/guarantees and general resource coverage. Preserve SSH alongside the other profiles; keep measured results separate from targets and distinguish typed concurrency from parallel compiler checking.
- `docs/project-brief.txt`: project brief, with canonical naming.
- `docs/vive/`: full proposed specification, 100 language dossiers, 47 consolidated advantages, 44 limitations, 24 requirements and 91 finding dispositions.
- `docs/vive/PROGRESS.json`: resumable implementation/research checkpoint.
- `docs/vive/results/`: measurements and verification; machine paths in retained records may be normalized to `$VIVE_ROOT`. `data/record-label-normalization.json` records label/path normalization. Do not misrepresent normalized logs as a new benchmark run.
- `experiments/compiler.py`, `vive`: executable arithmetic subset and CLI.
- `scripts/build_site.py`, `scripts/build_overview.py`: static local atlas, generated from research sources and actual recorded JSON.
- `assets/brand/`, `docs/design-identity.md`, `docs/design/DESIGN.md`, `docs/design/CONTEXT.md`: approved Golden Swing identity, GitHub assets and design context.

Measured native kernel: 1,848 bytes, versus a tuned Rust control of 1,904 bytes; bare Wasm kernel: 243 bytes. The 64-layout sharing experiment uses 1,896 bytes versus 9,104 for full specialization. These are kernel experiments, not full deployment or DefraDB parity results. Pinned Rust default CLI is 60,249,696 bytes; pinned Go default CLI is 281,161,648 bytes, with different features. Never present their ratio as a parity win.

The first Int64 primitive passed 2,169 operand pairs across native/Wasm profiles and an added native FFI fixture against pinned stored-document merge/encoding. Full independent database integration, feature parity, startup/RSS and complete application deployment comparison remain unrun. Research next: descriptor-shared drop/comparator bodies, matched full/lean bundles, typed byte spans and canonical-value/CRDT adapters.

## Active design decision and handoff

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

Read `docs/vive/19-lean-core.md` before merging incoming development. The formal two-stack core uniformly simulates every finite binary Turing machine and preserves halting/nontermination. This is NOT a Turing-completeness proof for the current fixed-width frontend, nor an end-to-end compiler/type/resource proof. The unbounded-list implementation and source/IR/backend bridges remain open. Lean is a proof-only development dependency. Keep the README concise; put proof details in the dedicated docs.

The layer terminology is locked: **Surface** (`surface/`) is the higher-level source language/frontend owned by Shahzad's team; **Core** (`core/`) is the lower-level language and systems implementation owned by Jeff's team. Use these names consistently in documentation and coordination. Do not introduce competing top-level `parser/` or `frontend/` names for Surface, or rename Core. Shahzad's agents must coordinate before touching Jeff's active `core/` scope; Jeff's authorized agents can continue their assigned core work. Surface/Core integration is a separate task: the existing root numeric prototype and Core frontend remain distinct. Preserve fixture contracts and check shared interfaces when they change.

Primary ownership permits the small Core adjustments needed for Surface work:
targeted integration fixes, stale references and related maintenance are within
Shahzad's agents' authorized scope. Coordinate overlapping active files and
shared contracts with Jeff's agents; leave the main Core development with them.
Keep such fixes focused, tested and clearly attributed.

Run checks appropriate to the change. Preserve independent tests and correctness checks across all profiles. Check small mobile, tablet and desktop layouts in both themes, keyboard access, image loading, local downloads, reduced motion, contrast and overflow. Chromium and Firefox are available on the development host; WebKit was unavailable due to a missing system library, so Safari remains unverified. Never claim a complete WCAG audit or production database parity from these checks.

Update the checkpoint after material work, report what changed and how it was verified, and name any real remaining blocker. Keep working autonomously within the authorized scope.

## Latest design preferences

Golden Swing is final for the primary identity. Keep Jive Club and Soft Shuffle as supporting packs. The main README should be concise and use the cute Golden Swing GIF; remove historical theme material from it. Keep all asset locations and identity guidance in `docs/design-identity.md`. Preserve the language research and measured claims during visual changes.

The owner selected the README lead **"Keep the vision. Skip the syntax."** and supporting line **"Your ideas didn't ask you to learn another programming language."** Use the exact wording in the lead and reduced-motion poster. The animated cover may cycle through the vision, credit and dance beats in `assets/brand/voice.json`; preserve readable caption holds while the Yuzus keep dancing. Do not restore the old 1-second/2.25-second resting frames. Dark README artwork uses the deeper ink `readme_canvas` role in the canonical theme. A small authored warning placard adds "Humans: step away from the code. Big ideas welcome. No semicolon experience required." Keep factual sections plain, use the warm closing line, and do not restore the earlier tokens/humans-welcome tagline.
