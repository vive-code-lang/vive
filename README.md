<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/mascots/round-03/readme-dark.png">
  <img src="assets/mascots/round-03/readme-light.png" alt="Vive: think deeply, ship smaller. Two linked golden Yuzus in dark glasses dancing the jive.">
</picture>

# Vive

A language design lab for agent-assisted systems. The goal is lower total effort to produce correct software, strong resource guarantees, and smaller complete deployments.

**Research release 0.2.** The full language is a provisional specification. This repository includes an executable numeric-domain and arithmetic compiler experiment, resource-path checker, controlled fault tests, and a local research atlas. A production compiler and DefraDB port remain future work.

**Design review 0.2:** [start from first principles](docs/vive/17-first-principles.md). The prototype's `i64` syntax is a control. The next candidate separates semantic numeric domains from physical storage, infers routine local types, and evaluates compact text and structured agent edits using whole-task correctness, tokens, compile latency and complete deployment cost. Final syntax and defaults await those experiments.

[Specification](docs/vive/06-language-specification.md) - [100-language audit](docs/vive/02-language-audit.md) - [Smaller binaries](docs/vive/14-size-optimization.md) - [Build plan](docs/vive/13-roadmap.md)

## Open the atlas

```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
./vive docs
```

Open **[localhost:8787](http://localhost:8787)**. The visual overview brings together interactive binary-size comparisons, a code-growth chart, searchable dossiers for all 100 languages, measured achievements, design decisions, and the DefraDB acceptance path. Try the real local Wasm kernel, then follow links into the complete specification, raw data and source provenance.

Vive comes from *jive*. The current Yuzu direction pairs warm cream and deep forest with two linked dancing citrus mascots. [Compare the three new illustration styles, light/dark configurations and moving assets locally](http://localhost:8787/brand/mascots/yuzu.html). Jive Club is the working preview; the final illustration choice remains open.

The atlas includes full-text search, light/dark themes, responsive reading layouts and source downloads. Fonts and assets are self-hosted; no account or hosted service is required. Charts are generated from recorded experiment results, and all dossiers remain available without JavaScript.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/atlas-preview-dark.png">
  <img src="assets/atlas-preview.png" alt="The local Vive research overview with interactive measured binary-size comparisons">
</picture>

## The research

The audit preserves all **100 numbered entries** from the requested source. Each has a substantive dossier with mechanisms, costs, agent lessons, source provenance, deployment limits, and an initial disposition. Thirteen dossiers retain a retrieval limitation or deeper evidence gap.

There are exactly two canonical consolidated findings lists:

- [MASTER_PROS](docs/vive/MASTER_PROS.md): 47 distinct advantages and positive mechanisms.
- [MASTER_CONS](docs/vive/MASTER_CONS.md): 44 distinct costs, limitations, and failure modes.

All 91 findings map into [design dispositions and conflicts](docs/vive/design-coverage.md), [24 requirements](docs/vive/05-requirements.md), and [three architecture alternatives](docs/vive/04-architecture.md). Recommendations remain proposals until implemented and validated.

## Try the executable subset

The first domain-inference milestone is executable: [numeric domains and inferred helpers](docs/vive/18-domain-frontend.md). Try `./vive run examples/domains/kernel.vive --input 10`, then inspect its contracts with `./vive api examples/domains/kernel.vive`. It returns 285 without machine-width annotations in its function body. The prototype still uses a signed 64-bit transport; narrow storage and full language inference remain future work.

Requires Python 3 and Clang. Node.js runs the Wasm checks; Rust supplies the matched native reference. Native linking prefers LLD, including the installed Rust toolchain's copy, with a logged system-linker fallback. Wasm linking uses `wasm-ld` or the installed Rust toolchain's linker. The native prototype currently targets a Linux shared-library host.

```bash
./vive check examples/prototype/kernel.vive
./vive run examples/prototype/kernel.vive --input 10
./vive build examples/prototype/kernel.vive --target wasm
./vive experiment all
./vive verify
```

The sum-of-squares kernel returns **285** for input 10. Its frontend checks `i64`/`bool` types, calls, locals, mutation, control flow, and returns, then emits C for Clang. Arithmetic checks stay enabled across development, size, and speed profiles. The native artifact is a shared kernel, not a standalone application.

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="assets/brand/animations/vive-cli-poster.png">
  <img src="assets/brand/animations/vive-cli.gif" alt="Actual Vive CLI output: version, type-checking the example, and executing the kernel to return 285" width="1100">
</picture>

The walkthrough uses actual command output. Playback timing is edited and does not measure compiler speed.

Resource/effect/generic/module/async rules in the full specification are not implemented by this frontend. Resource experiments use a separate acyclic JSON control-flow representation, and the SSH faults use controlled fake resources.

The first Defra-specific primitive uses explicit `wrapping_add` for Int64 counter operands, matching upstream arithmetic at overflow boundaries. Ordinary `+` remains checked. It passes 2,169 pairs against Go/Rust controls on native and Wasm across all profiles; full CRDT/storage integration is still ahead. [Source](examples/defra/int64_counter.vive) and [baseline investigation](docs/vive/15-defra-baselines.md).

## Let the evidence decide

The native size-profile kernel is now **1,848 bytes**, down from **13,256 bytes**: **86.1% smaller**, retaining both exports, overflow traps and unwind tables. Native overflow intrinsics reduce executed code; LLD removes most file padding. The size profile checks three optimization choices and selects the smallest linked artifact. Development and speed builds use one choice.

The strongest direct-trap Rust controls use **1,904 bytes** with the same linker and metadata policy. Their warm kernel timings are close to the candidate: this is a modest kernel advantage, not evidence of universal superiority. In a separate 64-layout experiment, sharing uses **1,896 bytes** versus **9,104 bytes** for tuned full specialization; shared Rust achieves **1,920 bytes**. Two hot specializations plus a shared fallback use **2,064 bytes**. These results favor deliberate sharing and selective specialization, with measured speed tradeoffs.

A **243-byte bare Wasm kernel** passes the arithmetic fixtures, with no executed Rust-Wasm baseline or full application comparison. Complete deployment size, startup and RSS remain unmeasured. [Read the experiments, proof assumptions and raw results](docs/vive/14-size-optimization.md).

Twenty resource-path accept/reject fixtures and nine controlled cleanup scenarios pass. The synthetic scheduler reuses cached queries and speeds up clean work with multiple workers, while some small edits get slower. These observations guide the design; they do not establish production safety, lower agent costs, or full type-checker performance. Exact commands, hardware, limits, and raw results are [published here](docs/vive/12-results.md).

Reproduce the deeper size experiments, including 192 solver-checked index lemmas and equally tuned Rust controls:

```bash
.venv/bin/pip install -r requirements-research.txt
./vive experiment size-optimization
./vive experiment generic-sharing
.venv/bin/python scripts/verify_size.py
```

The generic-sharing tool is a controlled backend experiment; source-language generics and automatic proof-driven lowering are still proposed.

## The ultimate test: DefraDB

The acceptance workload is feature-equivalent DefraDB: queries, CRDTs, canonical IDs, storage, authorization, encryption, migrations, networking, and embedding. Compare pinned Go, Rust, and candidate implementations using independent integration/FFI tests and complete deployment footprint. Match full and lean capability bundles explicitly.

Pinned Go/Rust application builds and retained-code attribution are now tracked in the [baseline report](docs/vive/15-defra-baselines.md). The first source primitive matches Int64 operand arithmetic. An added native FFI fixture also matches the pinned stored-document merge and encoded records; integration through the full independent database harness remains next. The pinned Lens engine already shares initialization and retains a Wasmtime compiler; test smaller execution strategies against all sandbox and new-module requirements before choosing one. Retained Rust libraries and external runtimes count in deployment size. A candidate full database and feature-equivalent performance/deployment comparison remain unrun. [Read the parity gate](docs/vive/10-defradb-parity.md).

## Workbench commands

| Command | Current behavior |
| --- | --- |
| `./vive check FILE` | Parse and type-check the arithmetic subset |
| `./vive run FILE --input N` | Build and invoke a one-argument native kernel |
| `./vive build FILE --target native\|wasm` | Emit C and build a shared library or bare Wasm module |
| `./vive build FILE --export NAME` | Select explicit ABI roots; repeat for multiple exports |
| `./vive build FILE --unwind-tables keep\|omit` | Choose native unwind metadata explicitly; default keep |
| `./vive experiment resources\|size\|parallel\|all` | Reproduce selected feasibility measurements |
| `./vive experiment size-optimization\|generic-sharing\|all-research` | Reproduce advanced size attribution, sharing and proof experiments |
| `./vive experiment defra-counter` | Check the scalar Int64 operand rule against Go 1.26.10 and Rust 1.98 controls; requires isolated pinned baseline checkouts |
| `./vive verify` | Check research integrity and meaningful subset regressions |
| `./vive docs [--port 8787]` | Build and serve the local atlas |

## Repository map

```text
vive                        Research workbench command
prompt/1_Intro.txt           Project brief, canonical naming
docs/vive/                  Specification, research, decisions, roadmap
docs/vive/languages/        All 100 dossiers
docs/vive/data/             Inventories, provenance, requirements, matrices
docs/vive/results/          Raw experiments and browser verification
examples/prototype/         Executable arithmetic programs
experiments/                Isolated feasibility tools
scripts/                   Docs, research generation and verification
assets/mascots/            Yuzu art, themes, icons and motion sources
assets/brand/              Earlier geometric kit pending final mascot choice
DESIGN.md                  Visual system and scope
```

Start contributing with [the prioritized backlog](docs/vive/13-roadmap.md), [evaluation protocols](docs/vive/11-evaluation.md), and [resumable progress](docs/vive/PROGRESS.json). Preserve independent tests and distinguish documented, proposed, measured, and unrun claims. Choose a project license before external distribution; bundled fonts retain their OFL licenses.

## The Vive identity

The current direction is **Yuzu**, with linked dancing citrus partners. Compare the [three-style studio](http://localhost:8787/brand/mascots/yuzu.html), inspect the [complete light/dark color roles](assets/mascots/themes.json), or read the [art notes and exact prompts](assets/mascots/round-03/concepts.json).

| Jive Club / our starting pick | Golden Swing | Soft Shuffle |
| :---: | :---: | :---: |
| <img src="assets/mascots/round-03/originals/19-yuzu-jive-club.png" alt="Retro linked Yuzus with angular dark glasses and opposite jive kicks" width="250"> | <img src="assets/mascots/round-03/originals/20-yuzu-golden-swing.png" alt="Rounded cartoon linked Yuzus with glossy dark glasses" width="250"> | <img src="assets/mascots/round-03/originals/21-yuzu-soft-shuffle.png" alt="Soft sculptural linked Yuzus with chunky dark glasses" width="250"> |

The illustration style is still open for the owner's final choice. `make yuzu-assets` regenerates the working covers, simplified icons and optional moving downloads. Final logo lockups, the complete export set and removal of earlier explorations follow that choice.

Vive is the sole project name: `./vive`, `.vive`, and `docs/vive/`. [Identity and naming notes](docs/vive/16-vive-identity.md).

Earlier work remains reviewable in the [original mascot gallery](http://localhost:8787/brand/mascots/), [Clover/Yuzu explorations](http://localhost:8787/brand/mascots/themes.html) and [geometric asset gallery](http://localhost:8787/brand/). Local download bundles are generated by `./vive docs`; generated ZIPs are excluded from Git.
