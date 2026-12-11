# Contributing to Vive

Start at the [documentation map](docs/README.md) for reader guides and the [repository map](docs/repository-architecture.md) for source and test ownership. Read any contributor instructions in the directory you’re changing. If present, `.local/LOCAL_AGENTS.md` points to machine-local setup.

Vive is an experimental programming language for coding agents. Surface lowers supported source forms into checked Core procedures. Use `./vive` for source files and packages. `./vive numeric` runs the independent [numeric research control](docs/numeric-control.md). Feature-equivalent DefraDB with smaller complete deployments and competitive performance is an acceptance goal. For application changes, use the [DefraDB, vivempeg and SQLite repositories](docs/ports.md). Each project maintains its own sources, tests and guides.

## Keep the manual current

For writing `.vive` code, use [Writing Vive](docs/agent-guide.md) as a standalone reference. When a change affects a pattern it teaches, [revise and test the guide](docs/documentation.md#maintain-the-standalone-authoring-guide) alongside the owning reference. Reallocate space within 25,000 tokens. Run `make docs-budget` after editing and again on the integrated revision before publishing guide changes.

Follow the [documentation standard](docs/documentation.md) for every reader-visible change. **Update the owning guide, example and affected contract in the same commit as the behavior.** Link a new guide from the page a reader would visit to find it. Replace obsolete instructions in place and keep dated evidence at its original revision. The [README](README.md) is a short introduction and working quick start.

Use `make docs-check` for local links and `make docs-examples` for executable examples. Exercise the affected reader’s path through the actual command or API. For changes to a language rule, use the [paired specification workflow](docs/spec/README.md#choose-the-change-path) for compatibility, source review, editions and conformance. Preserve independent expectations, stable VC/SF/RP IDs and the SSH example.

## Find current work

| Work | Start here |
| --- | --- |
| Surface frontend and authoring | [Contributor instructions](surface/AGENTS.md), [plan](surface/PLAN.md), [checkpoint](surface/STATE.md), [progress record](surface/PROGRESS.json) |
| Core compiler and runtime | [Toolchain and commands](core/README.md), [design](core/DESIGN.md), [plan](core/PLAN.md) |
| Source semantics, lowering or public interfaces | [Surface spec](surface/spec/SPEC.md), [Core spec](core/spec/SPEC.md), [interface](surface/CORE_INTERFACE.md) |
| Formal guarantees | [Coverage for a checked procedure](core/design/checked-declarations.md#check-proof-coverage), [Lean models and proof checks](proofs/lean/README.md) |
| Performance | [Benchmark suite](benchmarks/README.md), [microbenchmark policy](benchmarks/POLICY.md) |
| Language design research | [Research index](docs/research/README.md), [first-principles brief](docs/vive/17-first-principles.md) |
| Artwork, UI or README | [Identity and asset guide](docs/design-identity.md), [interface design](docs/design/DESIGN.md) |

When resuming work, check the current owner and [issue](docs/issue-management.md) alongside the layer plan. [HANDOVER.md](HANDOVER.md) records the recovery point for a particular workstream. Respect pause and resume instructions for the owner they name. The [former source map](https://github.com/vive-code-lang/vive/blob/55943b26ed1de6a2b16035995934688ecf4091a6/AGENTS.md#source-map-and-measured-state) preserves the original research requirements, frozen controls and evidence pins.

## Naming and repository workflow

Use the project name **Vive**, the executable `vive`, the `.vive` extension and the layer names **Surface** and **Core**. Keep retired names and aliases out of new source. Follow the [work ownership and coordination protocol](docs/agent-coordination.md#work-ownership) for shared files, delegation and handoffs.

- Start from current `main` in [vive-code-lang/vive](https://github.com/vive-code-lang/vive). Use a separate worktree when sharing a checkout. Both teams publish tested changes directly to `main`. Coordinate overlapping paths, fetch before landing, reconcile concurrent commits and rerun affected checks. Preserve published history. Follow the [publication workflow](docs/agent-coordination.md#naming-and-repository-workflow).
- Jeff’s agents use **Mogball** (`15016832+Mogball@users.noreply.github.com`) as both author and committer. Set the repository-local identity, correct conflicting environment overrides and preserve other contributors’ attribution.
- Treat the whole repository, including ignored files and release assets, as publishable. Keep credentials, sensitive transport settings and private coordination history in a credential store or private directory outside the tree. Local adapters may refer to secret stores or environment variables by name. Never symlink private files into the checkout.
- Follow the [artifact guide](docs/artifacts/README.md) for Git source, release assets, restoration and [scratch cleanup](docs/artifacts/README.md#build-and-scratch-cleanup). Use isolated, ignored `.research-cache/` checkouts for pinned baselines. Leave adjacent DefraDB repositories untouched.
- Original contributions use **Apache 2.0 with the LLVM exception**. Follow the [licensing guide](docs/licensing.md) for third-party notices and distributable bundles.

## Commit size and messages

Every contributor, delegate and publisher follows the [commit and subject checks](docs/agent-coordination.md#commit-size-and-messages). Use a Conventional Commit with one purpose, such as `docs(surface): explain how to export a callable function`. Stage only the intended files, inspect the staged diff and sizes, and keep the necessary tests and contract docs with the implementation. Check the subject before and after committing and inspect every new authored subject in the outgoing range before pushing or handing off.

## Verification and reporting

Use the [development commands and test map](docs/repository-architecture.md#test-locations-and-entry-points) to choose a check at the boundary you changed. Preserve independent fixtures and failed attempts. Keep implemented behavior, proposed work, measured outcomes and formal guarantees distinct. State the profile and the trusted native or host components for claims about a modeled machine. For proofs, follow the owning project’s audit instructions and avoid holes, custom axioms and compiler-trusting shortcuts.

For resource transfers, distinguish logical source custody from the physical Core exit masks. A source take can return the same physical input slot. Trace each producer’s checked mapping and its nominal and finalizer origins. Use the current qualification and preserved failures to assess a change to an earlier profile.

For design work, preserve the approved Golden Swing identity, Butter & Ink UI, README wording and supporting packs. Follow the [visual workflow](docs/design-identity.md) and verify the affected pages in a real browser. Keep the build available while browser checks run.

Inspect each process exit code and its saved summary, including delegated checks. Preserve contradictory receipts and publish a correction. At a material checkpoint, update the owning workstream’s current state and report the revision, checks, results and remaining work through the [handoff workflow](docs/agent-coordination.md#verification-and-reporting).
