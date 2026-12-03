# Original Vive feasibility study

In October 2026 the team asked whether a new language could help an agent deliver correct software at lower cost. It surveyed 100 languages, prototyped checked arithmetic and resource handling, and chose DefraDB to test whether the benefits would hold across an application. The [original recommendation](https://github.com/vive-code-lang/vive/blob/6541c8cf978eafc670cfc33ae39fe82ced3d7a34/docs/vive/index.md) records the decisions and measurements at that stage.

To write a program, start with the [first program](../first-program.md). To run the study's arithmetic compiler, follow the [numeric control guide](../numeric-control.md). To repeat a measurement, use the [experiment guide](../../experiments/README.md). For subsequent investigations, see the [research index](../research/README.md).

## Read the study

| Question | Starting point |
| --- | --- |
| Why consider a new language? | The [feasibility review](01-feasibility.md) lays out the competing approaches. The [100-language audit](02-language-audit.md) links each dossier and its evidence gaps. |
| How did a finding become a requirement? | Trace a finding from the [advantages](MASTER_PROS.md) or [limitations](MASTER_CONS.md) through the [design decisions](design-coverage.md) to the [acceptance criteria](05-requirements.md). |
| How did the source language evolve? | Read the [architecture alternatives](04-architecture.md), [first grammar](06-language-specification.md) and [proposed programs](examples.md), then the [first-principles review](17-first-principles.md) and [Surface and Core design](20-vive-2-design.md). For implemented rules, use the [Surface](../../surface/spec/SPEC.md) and [Core](../../core/spec/SPEC.md) specifications. |
| What could the prototypes check? | The [numeric frontend](18-domain-frontend.md) checked declared ranges. The [SSH study](07-resources-and-ssh.md) traced cleanup on each exit. The [independent Lean model](19-lean-core.md) proved properties of an idealized machine. Each chapter identifies the implementation or model behind its claims. |
| What did the team measure? | Read the [evaluation protocol](11-evaluation.md) beside the [recorded results](12-results.md). The [parallel checking](08-parallelism.md), [deployment](09-deployment-and-size.md) and [binary size](14-size-optimization.md) chapters explain the workloads and controls. |
| How was DefraDB used? | The [parity criteria](10-defradb-parity.md) define equivalent behavior. The [baseline builds](15-defra-baselines.md), [source study](19-defradb-language-design.md), [planner experiment](research/defradb-substitution.md) and [K-means proposal](21-defradb-compute-port.md) cover specific parts of the database. For runnable integrations, use the [port guide](https://github.com/vive-code-lang/defradb). |

The [bibliography](bibliography.md) and [supplemental research](03-supplemental-research.md) identify the sources. The [study checkpoint](PROGRESS.json) and [original roadmap](13-roadmap.md) record the work and priorities at the time. Find ongoing work in the [Surface plan](../../surface/PLAN.md) and [Core plan](../../core/PLAN.md).

## Executive recommendation

The study recommended evaluating a small, statically checked systems language against restricted Rust with equivalent agent tooling. Its proposed language used local inference, declared interfaces, explicit failure and effect types, unique ownership, checked cleanup and bounded tasks. The decision depended on the total cost of completing a task correctly, including the time and tokens an agent spent learning the interface and repairing mistakes.

### Delivered evidence

The survey produced 100 dossiers, 47 distinct advantages and 44 failure modes. All 91 findings mapped to design decisions and requirements. Thirteen dossiers recorded a retrieval or evidence gap. [Audit and provenance](02-language-audit.md)

The arithmetic prototype compiled through C and Clang to a native shared library and a bare Wasm module. A separate resource checker ran 20 acceptance and rejection fixtures over an acyclic intermediate representation. A simulated SSH driver exercised nine failure and cleanup scenarios. A synthetic compiler workload measured how much checking an edit invalidated. [Experiment results](12-results.md)

### What the results support

The native arithmetic kernel shrank from 13,256 to 1,848 bytes with both exports and unwind tables retained. Linker padding accounted for most of the savings. A Rust control using direct traps and the same linking policy occupied 1,904 bytes. In a separate 64-layout experiment, shared code occupied 1,896 bytes and full specialization occupied 9,104 bytes. The Rust implementation with sharing occupied 1,920 bytes. [Size attribution and timings](14-size-optimization.md)

More workers reduced the time for a clean synthetic build. Some small edits took longer with more workers. The resource fixtures established which paths the checker rejected and whether the simulated driver released its local handles. [Scheduling results](12-results.md#synthetic-query-scheduling) · [Resource results](12-results.md#resource-paths-and-controlled-faults)

### The ultimate test

The proposed application comparison required equivalent behavior in serialized data and IDs, conflict resolution, queries, authorization, encryption, migrations, networking and embedding. It counted foreign code and host runtimes toward total installed size. The provisional targets were 20% fewer agent tokens per completed task, a 20% smaller deployment, equivalent correctness and at most a 5% throughput loss. All four remained open at the end of the study. [Parity plan](10-defradb-parity.md)

### Next decision

The Rust baseline CLI occupied 60,249,696 bytes. Its enabled features differed from the Go build, which prevented a like-for-like size comparison. The Rust binary contained 852 families of repeated generic code totaling 10.3 MB. The study proposed measuring how much of that code could be shared in destruction and sorting routines. [Baseline builds and attribution](15-defra-baselines.md)

A wrapping-add primitive passed a native comparison against the pinned stored-document merge code. The team proposed testing canonical encoding and integration through the database's actual callers. The [first-port contract](research/defradb-2026-10-25/first-port-contract.md) specified an index planner and probe policy with Rust retaining storage and execution. The [decision ledger](research/defradb-2026-10-25/language-decisions.md) ties those proposals to their acceptance criteria.

## Correct a generated page

For an editorial correction, edit the generating source and rebuild from the retained data. Run the matching command from the repository root with Python 3. Review the changed pages alongside the source. For a new measurement, follow the [experiment guide](../../experiments/README.md) and the [evidence storage guide](../artifacts/README.md).

| Page to correct | Source of the text | Rebuild from saved inputs |
| --- | --- | --- |
| Language dossiers, audit and findings | [Dossier records](../../scripts/audit_data.py), [finding definitions](../../scripts/catalogue_data.py) and [dossier generator](../../scripts/build_research.py) | `make research PYTHON=python3` also rebuilds the requirements and summaries that depend on these records. |
| Requirements and design decisions | [Requirement definitions and matrix generator](../../scripts/build_matrices.py) | `python3 scripts/build_matrices.py` |
| Feasibility results and bibliography | [Report generator](../../scripts/build_results.py) | `python3 scripts/build_results.py` |
| Binary size study | [Size report generator](../../scripts/build_size_report.py) | `python3 scripts/build_size_report.py` |
| DefraDB baseline builds | [Baseline report generator](../../scripts/build_defra_report.py) | `python3 scripts/build_defra_report.py` |
