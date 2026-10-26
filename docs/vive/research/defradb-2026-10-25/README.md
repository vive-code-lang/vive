# DefraDB and Vive research, 25 October 2026

Start with the [main synthesis](../../19-defradb-language-design.md). This directory contains the deeper source investigations, proposed interface and decision ledger behind that recommendation. Proposed designs are not implemented features. Local source analysis, upstream CI execution, historical measurements and new probe results are labeled separately.

## Use the research

- [First-port contract](first-port-contract.md): concrete native interface, ownership, error behavior and acceptance for index planning and the probe controller.
- [Language decision ledger](language-decisions.md): 18 recommendations mapped to existing Vive requirements, with alternatives and falsification tests.
- [Design alternatives](design-alternatives.md): native Vive, improved Rust tooling, and a managed runtime as serious competing designs.
- [Go/Rust capability inventory](capability-inventory.md): source-present features, execution evidence and the first component's exclusions.
- [Independent adversarial review](adversarial-review.md): challenges to the recommendation and source-derived counterexamples.
- [Five reproduced semantic defects](semantic-probes.md): exact-head CI binary, same-collection before/after-index controls, and archived scripts/raw observations in [semantic-probes/](semantic-probes/).
- [Independent Float64 and pagination controls](independent-controls.md): sixth defect family, positive cursor/tied-key controls and a finite-list study model.
- [Current Go helper controls](go-helper-probes.md): six executed cases from the original Go comparison/array helpers, with the temporary test overlay and command receipt.
- [Source identities](source-manifest.json): exact repositories and compatibility pins.
- [Current upstream metric evidence](current-ci-metrics.json): exact-head artifact metadata, values and contamination qualifications.

## Specialist investigations

| Area | Research memo |
| --- | --- |
| Go request, planner and execution graph | [Go planner](go-planner.md) |
| Rust planner, query values and first port | [Rust planner](rust-planner.md) |
| Worker placement, cancellation and progress | [Runtime and scheduling](runtime-scheduler.md) |
| Canonical bytes, CRDTs and data representation | [Storage semantics](storage-semantics.md) |
| Native C/Rust/Go and browser embedding | [FFI and portability](ffi-portability.md) |
| Feature roots, code sharing and measurements | [Footprint and performance](footprint-performance.md) |
| Current executable and modeled Vive capabilities | [Vive gap analysis](vive-gap-analysis.md) |
| Independent oracles, CI and migration gates | [Parity and validation](parity-validation.md) |
| Authority, durable acknowledgement and retry effects | [Distributed effects](distributed-effects.md) |
| Storage-engine ownership, durability and targets | [Regolith boundary](regolith-boundary.md) |
| Vector precision, SIMD, ANN and text analysis | [Numeric and search workloads](numeric-search-workloads.md) |
| Wasm extension ABI, streams and sandbox budgets | [Plugin sandbox](plugin-sandbox.md) |

The databases were inspected at Go `a19570c8200a4e4d98fb572183157e828379cb98` and Rust `76e33a06a85d4e5108a59f2aac92070df70e51de`. Regolith was inspected at the Rust dependency's pinned `3c3607082c96c84c33a4afef0c7ceb981edfaf54`. Vive was inspected at local `24c01c056e8c6a5c406d775234351200fd46a930`. Read source-specific qualifications before reusing a claim against a different revision.

The source memos were written before the final local probes. Where a memo calls one of those five cases source-derived or unexecuted, the later [probe record](semantic-probes.md) provides its current evidence status. The probes used a `super-dev` CI binary, not a release build, and do not establish full parity or performance.
