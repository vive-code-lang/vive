# Executive recommendation

This page preserves the October 2026 feasibility recommendation and its original results. For the language and compiler as implemented, start at the [documentation map](../README.md). The [first-principles review](17-first-principles.md) records why the team reopened numeric defaults, syntax and architecture and kept the arithmetic subset as a control.

Pursue a small, statically checked systems core as a research candidate, and keep restricted Rust with equivalent agent tooling as its required competitor. The central question is whether the complete cost of producing correct software improves enough to justify a new language and ecosystem.

The [DefraDB source study](19-defradb-language-design.md) now connects that direction to both database implementations and the current Vive core. It recommends an initial index-planner and probe-policy port through a generated C boundary, with Rust retaining storage and execution. The [decision ledger](research/defradb-2026-10-25/language-decisions.md) maps the findings to existing requirements; the [first-port contract](research/defradb-2026-10-25/first-port-contract.md) makes the proposed interface and acceptance gates concrete.

The proposed design uses familiar source, local inference, declared module interfaces, explicit options/results/effects, unique ownership, checked cleanup obligations, bounded structured tasks, and independent native/Wasm host profiles. Those mechanisms are explained in [the provisional specification](06-language-specification.md), with alternatives and reversibility in [the architecture decisions](04-architecture.md).

## Delivered evidence

The source checklist has exactly 100 entries. Every entry has a dossier. The two canonical catalogues contain 47 distinct advantages and 44 distinct costs/failure modes. All 91 have design dispositions and requirement traces. Thirteen dossiers retain a retrieval limitation or deeper evidence gap; coverage is complete, semantic verification is explicitly bounded. [Audit and provenance](02-language-audit.md).

Executable feasibility work includes a primitive checked arithmetic frontend with a C/Clang native/Wasm bridge; 20 resource-IR accept/reject fixtures; nine controlled fake-SSH fault scenarios; and a synthetic concurrent query/cache experiment. [Results](12-results.md) disclose exact limits and raw data. A full compiler, resource type system, runtime, real SSH driver, agent-token study and DefraDB port are not implemented.

## What the results support

A tiny checked kernel can run through native and bare Wasm paths. Explicit resource-path accounting catches selected misuse in an acyclic IR; bounded local cleanup works in the controlled fake driver. A dependency-query/cache model can reuse checks and schedule independent work deterministically. These are feasibility observations, not production guarantees.

The size follow-up reduced the native checked kernel from 13,256 to 1,848 bytes, retaining both exports and unwind tables; the strongest equally linked direct-trap Rust controls are 1,904 bytes. Most file savings are linker padding; the arithmetic helper also becomes smaller and faster. A controlled 64-layout backend experiment uses 1,896 bytes with sharing versus 9,104 bytes with tuned full specialization. Shared Rust is 1,920 bytes. Sharing policy accounts for most of that gain and is available in Rust too. [Attribution, timings and proof limits](14-size-optimization.md).

More workers help clean synthetic work but can hurt small edits. Release optimization and hot specialization also have measurable build/speed costs. The evidence argues for selective policies and a serious Rust baseline.

## The ultimate test

DefraDB must retain the selected current Go/Rust capabilities, serialized data/IDs, CRDT convergence, queries, authorization, encryption, migrations, networking and embedding behavior. Public commits and tests are pinned in [the parity plan](10-defradb-parity.md). A lean build cannot beat a full build by dropping features. Retained foreign code and host runtimes count toward complete deployment footprint.

Provisional hurdles are 20% lower whole-task token cost, 20% smaller complete deployment on declared equivalent workloads, no correctness regression and at most 5% throughput loss. These thresholds need calibration. None is achieved by this research delivery.

## Next decision

The [application follow-up](15-defra-baselines.md) now builds both pinned CLIs and attributes retained code. The Rust default CLI is 60,249,696 bytes; its capabilities differ from the Go bundle, so there is no paired parity size ratio. In its actual code, 852 repeated generic families occupy 10.3 MB; those bytes are investigation targets, not predicted savings. Prioritize layout-compatible ordinary destruction and sorting bodies alongside database/query/network code. Keep Lens as a separately validated runtime experiment rather than assuming it dominates.

The first explicit wrapping-add operand primitive also passes a native FFI comparison with pinned stored-document merge code. Canonical encoding, shipping-path replacement and full independent integration suites remain next. Run the agent/syntax pilot and review resource/async rules before building the production frontend. Choose restricted Rust/tooling if it matches the benefits. The roadmap postpones self-hosting, GPU support, a registry, an IDE and final naming.

The [resumable checkpoint](PROGRESS.json) records completed artifacts, validation limits, evidence gaps and the next experiments.
