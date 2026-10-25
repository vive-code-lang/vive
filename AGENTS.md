# Vive contributor and agent context

## Purpose and truthfulness

Vive is a research-stage programming language for people directing coding agents. Its acceptance workload is feature-equivalent DefraDB, with smaller complete deployments and competitive performance. A production compiler and a full database rewrite are still unimplemented. Keep proposed, implemented, measured and unrun work clearly distinct.

The current Python frontend emits C for Clang. Version 0.2 adds declared numeric domains, local and monomorphic private-signature inference, range guards, canonical API fingerprints, and `./vive api FILE`. Read `docs/vive/18-domain-frontend.md`; try `examples/domains/kernel.vive`. The original checked i64/bool frontend remains a control, and `wrapping_add` supports full-range counter domains. Numeric ABI transport is still signed 64-bit; automatic narrow storage, generic polymorphism, effects/resources and a Rust frontend remain future work. Native artifacts are Linux shared libraries; Wasm is a bare kernel. Existing `bl_fn_` symbols are internal fixture contracts. Resource/SSH checks use separate controlled fixtures.

## Naming and repository workflow

- The sole project name is **Vive**. Use `vive`, `./vive`, `.vive`, and `docs/vive`. Do not restore retired names, launchers, extensions, storage keys, links or aliases.
- The owner authorized sensible automatic commits and pushes. Complete and verify a logical change, stage its intended files, commit with a clear message, then push to `origin` using SSH. Do not ask for repeated permission. Never force-push or overwrite unrelated remote work.
- Canonical origin: `git@github.com:vive-code-lang/vive.git`; default branch: `main`.
- Keep local environments, research checkouts, compiler output, generated site, browser screenshots, logs, credentials and generated ZIP bundles out of Git. Commit source, documentation, raw measurement data, authored/generated source art, font licenses and essential README imagery. Check the staged diff and file sizes before committing.
- Do not modify adjacent DefraDB repositories. Use ignored isolated `.research-cache/` checkouts for pinned baselines.

## Commands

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

The example returns 285. Do not rebuild expensive application baselines for a documentation or visual change. Brand regeneration uses `requirements-brand.txt` and `make brand`; deeper size/proof work uses `requirements-research.txt`. Browser scripts accept `PLAYWRIGHT_MODULE`, `CHROMIUM_PATH` or `BROWSER_PATH`, and `VIVE_DOCS_URL`. Use a real browser for visual work. Do not rebuild/delete `site/` while browser checks are running.

## Source map and measured state

- `prompt/1_Intro.txt`: project brief, with canonical naming.
- `docs/vive/`: full proposed specification, 100 language dossiers, 47 consolidated advantages, 44 limitations, 24 requirements and 91 finding dispositions.
- `docs/vive/PROGRESS.json`: resumable implementation/research checkpoint.
- `docs/vive/results/`: measurements and verification; machine paths in retained records may be normalized to `$VIVE_ROOT`. `data/record-label-normalization.json` records label/path normalization. Do not misrepresent normalized logs as a new benchmark run.
- `experiments/compiler.py`, `vive`: executable arithmetic subset and CLI.
- `scripts/build_site.py`, `scripts/build_overview.py`: static local atlas, generated from research sources and actual recorded JSON.
- `assets/mascots/round-03/`, `assets/mascots/yuzu-icons/`, `DESIGN.md`, `.impeccable.md`: current Yuzu identity preview and design context. `assets/brand/` is the earlier geometric kit pending final mascot replacement.

Measured native kernel: 1,848 bytes, versus a tuned Rust control of 1,904 bytes; bare Wasm kernel: 243 bytes. The 64-layout sharing experiment uses 1,896 bytes versus 9,104 for full specialization. These are kernel experiments, not full deployment or DefraDB parity results. Pinned Rust default CLI is 60,249,696 bytes; pinned Go default CLI is 281,161,648 bytes, with different features. Never present their ratio as a parity win.

The first Int64 primitive passed 2,169 operand pairs across native/Wasm profiles and an added native FFI fixture against pinned stored-document merge/encoding. Full independent database integration, feature parity, startup/RSS and complete application deployment comparison remain unrun. Research next: descriptor-shared drop/comparator bodies, matched full/lean bundles, typed byte spans and canonical-value/CRDT adapters.

## Active design decision and handoff

The owner also requested a first-principles reassessment of the entire language. Read `docs/vive/17-first-principles.md` before treating the revision 0.1 grammar or prototype `i64` as final. The recommended next candidate uses domain-directed local inference and explicit representation contracts at ABI/codec boundaries; exact integers and fixed-width semantics remain controls. Reopened decisions cover source form, memory, effects, generics, compiler budgets, backends, runtime roots and agent tooling. Human source readability is not a primary objective; total agent task success and cost are. G0-G2 and B016/B017 precede production syntax/type freeze. The executable `experiments/numeric_domains.py` is only a bounded interval/layout probe, not a new source compiler or binary-size result.

The owner rejected the abstract logo and requested cute fruit/animal mascots with opaque dark glasses. Vive derives from **jive**. Their current instruction is to use the **Yuzu palette with linked dancing Yuzus**, and generate distinct dance styles to help choose the final illustration.

The current studio is `/brand/mascots/yuzu.html`: **Jive Club** (retro swing illustration; our recommendation and the working header/README preview), **Golden Swing** (rounded cartoon) and **Soft Shuffle** (sculptural clay-style render). Art, exact prompts and checksums are in `assets/mascots/round-03/`. These PNGs are raster concept/source art, not vector masters. `assets/mascots/yuzu-icons/` contains an authored simplified vector mini-icon and exported ICO/app icons. Both semantic modes are recorded under `palettes.yuzu` in `assets/mascots/themes.json` and applied to the main atlas.

The owner has NOT finalized the illustration style. Do not treat our recommendation, a preview or browser favorites as their final choice. Once they finalize: record the approved source art and palette in a small lock file, develop the final small-size/monochrome/logo lockups and complete asset matrix, remove superseded/rejected assets and links, and finish the GitHub README. Earlier mascot studies and the geometric kit remain explicitly labeled as earlier explorations until then.

Use the Claude `/makeover` workflow and relevant design skills when available, without making them runtime dependencies. `make yuzu-assets` regenerates icons, README/OG covers and optional round-03 GIF/WebM/posters using Playwright Chromium and FFmpeg. Generated motion/ZIPs remain ignored; transparent source art, exact prompts, essential README/share imagery and icon exports are committed. Docs builds regenerate self-contained moving SVGs/configurations; optional GIF/WebM downloads appear only when rendered. The motion is a whole-composition sway around dance poses, not an articulated character rig.

## Verification and reporting

Run checks appropriate to the change. Preserve independent tests and correctness checks across all profiles. Check small mobile, tablet and desktop layouts in both themes, keyboard access, image loading, local downloads, reduced motion, contrast and overflow. Chromium and Firefox are available on the development host; WebKit was unavailable due to a missing system library, so Safari remains unverified. Never claim a complete WCAG audit or production database parity from these checks.

Update the checkpoint after material work, report what changed and how it was verified, and name any real remaining blocker. Keep working autonomously within the authorized scope.

## Latest design preferences

Yuzu is the current palette and linked dancing Yuzus the current mascot family. `/brand/mascots/yuzu.html` compares three distinct styles with six light/dark stages, two full configurations, source PNGs and opt-in SVG/GIF/WebM motion. Keep the earlier Clover/Nori/cherries studies accessible for comparison until the final style choice; they are historical preferences, not the current site theme. Preserve all research controls and measured claims during visual changes.
