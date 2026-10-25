# MASTER_PROS

This is one of exactly two canonical consolidated findings catalogues. It contains 47 deduplicated mechanism records from the complete numbered audit. Source-specific conditions and provenance are retained in linked dossiers. A qualitative lesson is not evidence that Vive has achieved it.

Definitions below synthesize mechanisms rather than rank languages. Concrete claims are scoped to their source/dialect. Confidence applies to the mechanism; agent-token and comparative-size benefits remain hypotheses. Detailed unresolved evidence is preserved per contributor. Cross-cutting synthesis is identified where several domains contribute.

## PRO-001

**Abi**. Explicit representation and a stable foreign calling boundary permit incremental library reuse.

Contributors: [1. C](languages/001-c.md). Sources: [1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: C ABI with opaque handles and ownership annotations. Proposed disposition: **targeted**. Cost/residual limitation: Wrappers, ABI tests, target layouts. Validation: FFI round trips and invalid ownership tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-042. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-002

**Abstraction**. Representation hiding separates client contracts from implementation choices.

Contributors: [2. Java](languages/002-java.md), [4. C++](languages/004-c.md), [31. Scala](languages/031-scala.md), [60. CLU](languages/060-clu.md). Sources: [2](https://docs.oracle.com/javase/specs/jls/se24/html/index.html), [4](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines), [31](https://docs.scala-lang.org/scala3/reference/contextual/index.html), [60](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-561.pdf).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Nominal records, private fields, declared interfaces. Proposed disposition: **targeted**. Cost/residual limitation: Interface and visibility checking. Validation: Change private layout without invalidating client checks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-007, CON-014, CON-031. Cross-cutting synthesis across multiple entries.

## PRO-003

**Algebraic data**. Closed alternatives and exhaustive matching exclude invalid state combinations.

Contributors: [68. F#](languages/068-f.md). Sources: [68](https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/discriminated-unions).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Tagged unions and exhaustive match. Proposed disposition: **targeted**. Cost/residual limitation: Tag layout and match diagnostics. Validation: Add a variant and require all affected matches to fail.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-004. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-004

**Array**. Bulk array operations expose shapes and remove repetitive index bookkeeping.

Contributors: [8. R](languages/008-r.md), [16. MATLAB](languages/016-matlab.md), [39. Fortran](languages/039-fortran.md), [53. APL](languages/053-apl.md), [75. J](languages/075-j.md), [93. S](languages/093-s.md). Sources: [8](https://cran.r-project.org/doc/manuals/r-release/R-lang.html), [16](https://www.mathworks.com/help/matlab/matlab_prog/vectorization.html), [39](https://gcc.gnu.org/onlinedocs/gfortran/), [53](https://docs.dyalog.com/20.0/files/Dyalog_Programming_Reference_Guide.pdf), [75](https://www.jsoftware.com/help/dictionary/contents.htm), [93](https://cran.r-project.org/doc/FAQ/R-FAQ.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional shaped-array library over spans. Proposed disposition: **deferred**. Cost/residual limitation: Shape rules, temporary allocation, numerical kernels. Validation: Shape-negative tests and transfer-inclusive kernel benchmarks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-002, CON-016, CON-017, CON-021, CON-026. Cross-cutting synthesis across multiple entries.

## PRO-005

**Bounded work**. Explicit budgets expose and constrain work on shared infrastructure.

Contributors: [37. Apex](languages/037-apex.md), [49. Solidity](languages/049-solidity.md). Sources: [37](https://developer.salesforce.com/docs/platform/salesforce-app-limits-cheatsheet/guide/salesforce-app-limits-platform-apexgov.html), [49](https://docs.soliditylang.org/en/latest/security-considerations.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Bounded task pools, channels, trace output, query budgets. Proposed disposition: **targeted**. Cost/residual limitation: Budget accounting and explicit exhaustion paths. Validation: Overload and resource-exhaustion fault tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-016, CON-030. Cross-cutting synthesis across multiple entries.

## PRO-006

**Cleanup**. Scope-associated cleanup releases resources on supported control-flow exits.

Contributors: [4. C++](languages/004-c.md), [5. C#](languages/005-c.md), [18. Rust](languages/018-rust.md), [38. Lua](languages/038-lua.md), [84. Nim](languages/084-nim.md). Sources: [4](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines), [5](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/statements/using), [18](https://doc.rust-lang.org/reference/destructors.html), [38](https://www.lua.org/manual/5.4/manual.html), [84](https://nim-lang.org/docs/destructors.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Checked using scopes and generated cleanup ladders. Proposed disposition: **targeted**. Cost/residual limitation: Hidden control-flow edges must remain inspectable. Validation: Normal, early, error, partial-init and cancellation paths.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-004, CON-005, CON-007, CON-009, CON-031. Cross-cutting synthesis across multiple entries.

## PRO-007

**Contracts**. Executable preconditions, postconditions and invariants clarify observable obligations.

Contributors: [64. Eiffel](languages/064-eiffel.md), [94. SPARK](languages/094-spark.md), [96. SystemVerilog](languages/096-systemverilog.md). Sources: [64](https://www.eiffel.org/doc/eiffel/Design_by_Contract_and_Assertions), [94](https://docs.adacore.com/spark2014-docs/html/ug/en/introduction.html), [96](https://verilator.org/guide/latest/languages.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Library assertions and independent contract tests initially. Proposed disposition: **partial**. Cost/residual limitation: Runtime checks and specification maintenance. Validation: Mutation tests that violate a contract without weakening it.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-008, CON-012, CON-027. Cross-cutting synthesis across multiple entries.

## PRO-008

**Data parallel**. Explicit work-item and memory-space information enables parallel kernel optimization.

Contributors: [87. OpenCL](languages/087-opencl.md). Sources: [87](https://registry.khronos.org/OpenCL/specs/3.0-unified/html/OpenCL_C.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional accelerator packages with typed device buffers. Proposed disposition: **deferred**. Cost/residual limitation: Drivers, transfer, device validation. Validation: Per-device correctness and end-to-end transfer benchmarks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-001. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-009

**Dataflow**. Dependency graphs expose independent work and causal ordering.

Contributors: [77. LabVIEW](languages/077-labview.md), [97. VHDL](languages/097-vhdl.md). Sources: [77](https://www.ni.com/docs/en-US/bundle/labview/page/block-diagram-data-flow.html), [97](https://ghdl.github.io/ghdl/quick_start/simulation/hello/index.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Compiler query DAG and explicit runtime task joins. Proposed disposition: **targeted**. Cost/residual limitation: Graph building, effects, scheduler overhead. Validation: Independent and chain graphs across core counts.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-012, CON-044. Cross-cutting synthesis across multiple entries.

## PRO-010

**Declarative**. Domain constraints can separate desired results from search or execution strategy.

Contributors: [34. Prolog](languages/034-prolog.md), [58. CLIPS](languages/058-clips.md), [70. GAMS](languages/070-gams.md), [98. Wolfram](languages/098-wolfram.md). Sources: [34](https://www.swi-prolog.org/pldoc/man?section=quickstart), [58](https://www.clipsrules.net/Documentation.html), [70](https://www.gams.com/latest/docs/UG_MAIN.html), [98](https://reference.wolfram.com/language/tutorial/Evaluation.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional solvers/rule libraries with bounded evaluation. Proposed disposition: **deferred**. Cost/residual limitation: Search termination and semantic teaching. Validation: Small independently solved fixtures and exhaustion tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-017, CON-033, CON-035. Cross-cutting synthesis across multiple entries.

## PRO-011

**Dsl**. Domain APIs reduce repeated scaffolding by exposing operations in problem vocabulary.

Contributors: [15. Ruby](languages/015-ruby.md), [56. CFML](languages/056-cfml.md), [62. Curl](languages/062-curl.md), [71. Groovy](languages/071-groovy.md), [73. Inform](languages/073-inform.md). Sources: [15](https://docs.ruby-lang.org/en/master/syntax/methods_rdoc.html), [56](https://docs.lucee.org/), [62](https://www.curl.com/products/), [71](https://groovy-lang.org/semantics.html), [73](https://ganelson.github.io/inform-website/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Ordinary typed libraries before extra grammar. Proposed disposition: **partial**. Cost/residual limitation: API discovery and domain teaching. Validation: Count complete task tokens including library summaries.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-013, CON-016, CON-024, CON-025. Cross-cutting synthesis across multiple entries.

## PRO-012

**Effects**. Explicit effect boundaries distinguish pure computation from external interaction.

Contributors: [89. PureScript](languages/089-purescript.md). Sources: [89](https://book.purescript.org/chapter8.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Finite named effect sets on public functions. Proposed disposition: **targeted**. Cost/residual limitation: Effect propagation and foreign declarations. Validation: Reject undeclared I/O and unsafe effects.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-019. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-013

**Embedding**. A small host interface makes application extension feasible without recreating the host.

Contributors: [38. Lua](languages/038-lua.md), [69. Forth](languages/069-forth.md), [91. Ring](languages/091-ring.md). Sources: [38](https://www.lua.org/manual/5.4/manual.html), [69](https://forth-standard.org/standard/intro), [91](https://ring-lang.github.io/doc1.24/introduction.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Opaque C handles and optional Wasm component adapters. Proposed disposition: **partial**. Cost/residual limitation: Boundary validation, host footprint. Validation: Embed a deterministic kernel in a native and Wasm host.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-004, CON-014, CON-038. Cross-cutting synthesis across multiple entries.

## PRO-014

**Explicit allocation**. Visible allocation policy allows callers to control lifetime and allocation failure.

Contributors: [100. Zig](languages/100-zig.md). Sources: [100](https://ziglang.org/documentation/0.14.0/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Allocator capabilities and scoped arenas in libraries. Proposed disposition: **targeted**. Cost/residual limitation: Longer signatures and lifetime constraints. Validation: Fault-injected allocation failure and peak-memory tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-032. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-015

**Gradual**. Boundary annotations allow safety improvements without an all-at-once rewrite.

Contributors: [7. PHP](languages/007-php.md). Sources: [7](https://www.php.net/manual/en/language.types.declarations.php).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Validated foreign adapters rather than dynamic safe modules. Proposed disposition: **partial**. Cost/residual limitation: Duplicated schemas and wrapper maintenance. Validation: Reject invalid foreign values before safe code observes them.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-006. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-016

**Immutable data**. Immutable values simplify sharing and reduce accidental state dependencies.

Contributors: [59. Clojure](languages/059-clojure.md). Sources: [59](https://clojure.org/reference/refs).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Immutable bindings and shared borrows by default. Proposed disposition: **targeted**. Cost/residual limitation: Copies or persistent-node allocation when needed. Validation: Reject mutation through shared access.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-040. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-017

**Inference**. Local inference removes redundant annotations while preserving static checking.

Contributors: [61. Crystal](languages/061-crystal.md), [79. ML](languages/079-ml.md), [85. OCaml](languages/085-ocaml.md). Sources: [61](https://crystal-lang.org/reference/latest/syntax_and_semantics/type_inference.html), [79](https://smlfamily.github.io/), [85](https://ocaml.org/manual/5.3/parallelism.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Bidirectional local inference with declared public types. Proposed disposition: **targeted**. Cost/residual limitation: Annotation burden at boundaries. Validation: Check bodies independently from private dependencies.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-015, CON-018, CON-029. Cross-cutting synthesis across multiple entries.

## PRO-018

**Interfaces**. Declared module contracts support separate reasoning and compilation.

Contributors: [10. Go](languages/010-go.md), [19. Delphi/Object Pascal](languages/019-delphi-object-pascal.md), [43. TypeScript](languages/043-typescript.md), [80. Modula-2](languages/080-modula-2.md). Sources: [10](https://go.dev/ref/spec), [19](https://docwiki.embarcadero.com/RADStudio/Athens/en/Procedures_and_Functions_(Delphi)), [43](https://www.typescriptlang.org/docs/handbook/type-compatibility.html), [80](https://gcc.gnu.org/onlinedocs/gm2/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Versioned semantic interface records and content hashes. Proposed disposition: **targeted**. Cost/residual limitation: Public annotations and cycle handling. Validation: Private-body edit invalidation and cycle diagnostics.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-011, CON-016, CON-031, CON-043. Cross-cutting synthesis across multiple entries.

## PRO-019

**Interop**. Explicit foreign adaptation permits incremental adoption of existing native software.

Contributors: [17. Objective-C](languages/017-objective-c.md), [100. Zig](languages/100-zig.md). Sources: [17](https://clang.llvm.org/docs/AutomaticReferenceCounting.html), [100](https://ziglang.org/documentation/0.14.0/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: C-compatible wrappers around Rust libraries. Proposed disposition: **targeted**. Cost/residual limitation: Rust ABI is unstable; packaging can retain large dependencies. Validation: Pinned ABI conformance and whole-footprint measurement.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-009, CON-032. Cross-cutting synthesis across multiple entries.

## PRO-020

**Isolation**. Separated mutable state and explicit messages reduce accidental shared-memory access.

Contributors: [24. Dart](languages/024-dart.md), [67. Erlang](languages/067-erlang.md). Sources: [24](https://dart.dev/language/concurrency), [67](https://www.erlang.org/doc/system/ref_man_processes.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Move-only task transfer and typed bounded channels. Proposed disposition: **targeted**. Cost/residual limitation: Copy/serialization cost and protocol design. Validation: Reject borrowed scope escape and unsafe cross-task aliases.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-022, CON-041. Cross-cutting synthesis across multiple entries.

## PRO-021

**Layout control**. Explicit layouts and sections permit targeted hardware/size optimization.

Contributors: [1. C](languages/001-c.md), [13. Assembly language](languages/013-assembly-language.md). Sources: [1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf), [13](https://sourceware.org/binutils/docs/as/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: repr(C), explicit scalar widths, backend section control. Proposed disposition: **partial**. Cost/residual limitation: Portability constraints and padding. Validation: Cross-target layout fixtures and disassembly inspection.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-039, CON-042. Cross-cutting synthesis across multiple entries.

## PRO-022

**Lexical scope**. Lexical bindings make name resolution and resource scope predictable.

Contributors: [33. Scheme](languages/033-scheme.md), [52. Algol](languages/052-algol.md). Sources: [33](https://small.r7rs.org/attachment/r7rs.pdf), [52](https://www.masswerk.at/algol60/report.htm).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Lexical scope with no implicit ambient imports. Proposed disposition: **targeted**. Cost/residual limitation: A small amount of explicit qualification. Validation: Shadowing and scope-exit negative tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-017. Cross-cutting synthesis across multiple entries.

## PRO-023

**Libraries**. Established libraries eliminate implementation work that syntax cannot eliminate.

Contributors: [3. Python](languages/003-python.md). Sources: [3](https://docs.python.org/3/reference/datamodel.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Reuse tested Rust/C packages through explicit boundaries. Proposed disposition: **partial**. Cost/residual limitation: Dependency footprint, licenses, wrapper context. Validation: Dependency tasks compared against direct Rust reuse.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-013. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-024

**Local checking**. Small explicit dependency units permit independent checking and narrow invalidation.

Contributors: [10. Go](languages/010-go.md). Sources: [10](https://go.dev/ref/spec).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Parse interfaces before parallel body checking. Proposed disposition: **targeted**. Cost/residual limitation: Graph critical paths and cache costs. Validation: Measure check-only clean and incremental phases.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-031. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-025

**Metaprogramming**. Structured source transformations can eliminate repetitive generated implementation.

Contributors: [33. Scheme](languages/033-scheme.md), [36. Lisp](languages/036-lisp.md). Sources: [33](https://small.r7rs.org/attachment/r7rs.pdf), [36](https://www.lispworks.com/documentation/HyperSpec/Body/03_a.htm).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Compiler-owned derives first; sandboxed generators later. Proposed disposition: **deferred**. Cost/residual limitation: Expansion size, cache invalidation, source maps. Validation: Expansion budgets and generated-source diagnostics.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-007, CON-017. Cross-cutting synthesis across multiple entries.

## PRO-026

**Migration**. A planned compatibility boundary reduces adoption cost for existing programs.

Contributors: [14. Visual Basic](languages/014-visual-basic.md), [41. Hack](languages/041-hack.md), [43. TypeScript](languages/043-typescript.md), [55. Carbon](languages/055-carbon.md). Sources: [14](https://learn.microsoft.com/en-us/dotnet/visual-basic/language-reference/statements/option-strict-statement), [41](https://docs.hhvm.com/hack/getting-started/tools/), [43](https://www.typescriptlang.org/docs/handbook/type-compatibility.html), [55](https://github.com/carbon-language/carbon-lang).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Constrained Rust projection as a competing prototype. Proposed disposition: **targeted**. Cost/residual limitation: Two source maps and semantics agreement. Validation: Same held-out tasks against direct Rust and projection.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-006, CON-016, CON-023, CON-043. Cross-cutting synthesis across multiple entries.

## PRO-027

**Null safety**. Explicit optional values make absence visible in the static interface.

Contributors: [28. Kotlin](languages/028-kotlin.md). Sources: [28](https://kotlinlang.org/docs/null-safety.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Option[T], exhaustive matching, no implicit null. Proposed disposition: **targeted**. Cost/residual limitation: Some unwrap/match boilerplate. Validation: Reject use of absent values and unchecked foreign pointers.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-004. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-028

**Object pipeline**. Typed pipeline values avoid repeatedly parsing text between operations.

Contributors: [50. PowerShell](languages/050-powershell.md). Sources: [50](https://learn.microsoft.com/en-us/powershell/module/microsoft.powershell.core/about/about_pipelines).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Typed iterators and structured process results. Proposed disposition: **partial**. Cost/residual limitation: Schema and adapter definitions. Validation: Malformed-input and schema-change pipeline tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-016. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-029

**Ownership**. Unique ownership and constrained borrowing protect lifetime and mutation relationships.

Contributors: [18. Rust](languages/018-rust.md), [81. Mojo](languages/081-mojo.md), [84. Nim](languages/084-nim.md). Sources: [18](https://doc.rust-lang.org/reference/destructors.html), [81](https://docs.modular.com/mojo/manual/values/ownership/), [84](https://nim-lang.org/docs/destructors.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Affine ordinary values, lexical borrows, stricter resource obligations. Proposed disposition: **targeted**. Cost/residual limitation: Aliasing restrictions and explicit transfer. Validation: Use-after-move, alias, and lifetime compile-fail corpus.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-005, CON-009, CON-023. Cross-cutting synthesis across multiple entries.

## PRO-030

**Parallel runtime**. Explicit shared-memory parallel primitives make CPU work available beyond one event loop.

Contributors: [85. OCaml](languages/085-ocaml.md). Sources: [85](https://ocaml.org/manual/5.3/parallelism.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Opt-in scoped worker pool with bounded parallel map. Proposed disposition: **targeted**. Cost/residual limitation: Startup, scheduling, synchronization. Validation: Useful-work scaling and small-input sequential threshold.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-029. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-031

**Platform**. A widely available host reduces application distribution and setup work.

Contributors: [6. JavaScript](languages/006-javascript.md), [45. ActionScript](languages/045-actionscript.md), [76. JScript](languages/076-jscript.md). Sources: [6](https://tc39.es/ecma262/), [45](https://airsdk.dev/reference/actionscript/3.0/flash/events/EventDispatcher.html), [76](https://learn.microsoft.com/en-us/openspecs/ie_standards/ms-es3/8aea05e3-8c1e-4a9a-9614-31f71e679462).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Browser Wasm adapter and native deployment packages. Proposed disposition: **partial**. Cost/residual limitation: Host capability differences and glue. Validation: Clean-machine setup and host capability conformance.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-006, CON-021. Cross-cutting synthesis across multiple entries.

## PRO-032

**Portable ir**. A specified intermediate representation decouples frontend checking from machine targets.

Contributors: [2. Java](languages/002-java.md). Sources: [2](https://docs.oracle.com/javase/specs/jls/se24/html/index.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Typed ownership/effect IR lowered to native and Wasm. Proposed disposition: **targeted**. Cost/residual limitation: Backend implementation and semantic validation. Validation: Differential native/Wasm observable behavior.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-031. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-033

**Proofs**. Restricted semantics and explicit contracts permit stronger automated property checking.

Contributors: [94. SPARK](languages/094-spark.md). Sources: [94](https://docs.adacore.com/spark2014-docs/html/ug/en/introduction.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional proof tools over a stable IR and contracts. Proposed disposition: **deferred**. Cost/residual limitation: Annotations, solver cost and trust assumptions. Validation: Disclosed assumptions and proof-regression fixtures.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-027. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-034

**Protocol state**. State-indexed interfaces make legal protocol transitions inspectable.

Contributors: [57. CHILL](languages/057-chill.md). Sources: [57](https://www.itu.int/dms_pubrec/itu-t/rec/z/T-REC-Z.200-199311-S!!TOC-HTM-E.htm).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Nominal typestates with consuming transition calls. Proposed disposition: **targeted**. Cost/residual limitation: State explosion and wrapper author obligations. Validation: SSH unauthenticated/authenticated/closed negative cases.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-014. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-035

**Purity**. Pure computation boundaries support local reasoning and deterministic testing.

Contributors: [40. Haskell](languages/040-haskell.md), [59. Clojure](languages/059-clojure.md). Sources: [40](https://www.haskell.org/onlinereport/haskell2010/), [59](https://clojure.org/reference/refs).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Functions without declared effects cannot call effectful APIs. Proposed disposition: **targeted**. Cost/residual limitation: Explicit capability threading. Validation: Deterministic kernel fixtures and undeclared-effect errors.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-036, CON-040. Cross-cutting synthesis across multiple entries.

## PRO-036

**Query**. Query representations permit set-oriented planning and data-local optimization.

Contributors: [9. SQL](languages/009-sql.md), [90. Q](languages/090-q.md). Sources: [9](https://www.postgresql.org/docs/current/queries-table-expressions.html), [90](https://code.kx.com/q4m3/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Defra query engine reused first, query IR library later. Proposed disposition: **deferred**. Cost/residual limitation: Large planner and semantic compatibility surface. Validation: Pinned DQL fixtures, plans and data distributions.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-026, CON-034. Cross-cutting synthesis across multiple entries.

## PRO-037

**Safety partition**. Explicit safe and trusted regions make the proof boundary reviewable.

Contributors: [18. Rust](languages/018-rust.md), [23. D](languages/023-d.md). Sources: [18](https://doc.rust-lang.org/reference/destructors.html), [23](https://dlang.org/spec/memory-safe-d.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: unsafe functions require explicit unsafe call blocks. Proposed disposition: **targeted**. Cost/residual limitation: Human audit, foreign contracts, trust inventory. Validation: No silent safe-to-unsafe promotion.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-004, CON-005. Cross-cutting synthesis across multiple entries.

## PRO-038

**Schema**. Explicit data and serialization contracts preserve long-lived interoperability.

Contributors: [27. COBOL](languages/027-cobol.md), [63. DiBOL](languages/063-dibol.md), [83. NATURAL](languages/083-natural.md), [88. PL/I](languages/088-pl-i.md), [92. RPG](languages/092-rpg.md). Sources: [27](https://gnucobol.sourceforge.io/HTML/gnucobpg.html), [63](https://www.synergex.com/language/), [83](https://documentation.softwareag.com/natural/nat911win/print/pg.pdf), [88](https://www.ibm.com/docs/en/SSY2V3_6.1/pdf/lrm.pdf), [92](https://www.ibm.com/docs/en/i/7.5.0?topic=specifications-input).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Nominal records plus independently specified wire codecs. Proposed disposition: **targeted**. Cost/residual limitation: Schema evolution and exact encoding tests. Validation: Defra IDs, float bits, canonical CBOR and migration fixtures.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-007, CON-016, CON-021. Cross-cutting synthesis across multiple entries.

## PRO-039

**Small core**. A compact composable semantic kernel controls teaching and implementation surface.

Contributors: [33. Scheme](languages/033-scheme.md), [46. Tcl](languages/046-tcl.md), [51. ABC](languages/051-abc.md), [74. Io](languages/074-io.md). Sources: [33](https://small.r7rs.org/attachment/r7rs.pdf), [46](https://www.tcl-lang.org/man/tcl9.0/TclCmd/Tcl.html), [51](https://homepages.cwi.nl/~steven/abc/), [74](https://raw.githubusercontent.com/IoLanguage/io/master/README.md).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: One ordinary control syntax, no implicit conversions or dynamic eval. Proposed disposition: **targeted**. Cost/residual limitation: Some domain tasks require library calls. Validation: Language-surface budget and cold-start agent tasks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-013, CON-014, CON-017, CON-028. Cross-cutting synthesis across multiple entries.

## PRO-040

**Specialization**. Selective specialization can remove abstraction overhead for concrete hot paths.

Contributors: [4. C++](languages/004-c.md), [29. Julia](languages/029-julia.md). Sources: [4](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines), [29](https://docs.julialang.org/en/v1/manual/performance-tips/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Shared generic bodies by default with opt-in measured specialization. Proposed disposition: **partial**. Cost/residual limitation: Dispatch overhead versus code duplication. Validation: Symbol attribution, code-size and throughput sweeps.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-007, CON-037. Cross-cutting synthesis across multiple entries.

## PRO-041

**State machine**. Explicit state/event transitions clarify behavior and support replayable tests.

Contributors: [66. Elm](languages/066-elm.md), [78. Ladder Logic](languages/078-ladder-logic.md), [82. MQL5](languages/082-mql5.md). Sources: [66](https://guide.elm-lang.org/architecture/), [78](https://content.helpme-codesys.com/en/CODESYS%20LD%20FBD/_ldfbd_start_page.html), [82](https://www.mql5.com/en/docs/event_handlers).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Tagged state models and ordinary transition functions. Proposed disposition: **targeted**. Cost/residual limitation: Extra state modeling and transition fixtures. Validation: Event replay and invalid-transition tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-016, CON-019, CON-039. Cross-cutting synthesis across multiple entries.

## PRO-042

**Streams**. Streaming combinators avoid repeated loops and can bound intermediate storage.

Contributors: [12. Perl](languages/012-perl.md), [21. SAS](languages/021-sas.md), [44. AWK](languages/044-awk.md), [72. Icon](languages/072-icon.md). Sources: [12](https://perldoc.perl.org/perlsyn), [21](https://support.sas.com/documentation/cdl/en/basess/58133/HTML/default/a001290590.htm), [44](https://www.gnu.org/software/gawk/manual/html_node/Records.html), [72](https://www2.cs.arizona.edu/icon/docs/ipd266.htm).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Typed pull iterators with explicit failure and cancellation. Proposed disposition: **targeted**. Cost/residual limitation: Iterator abstraction and retained-state accounting. Validation: Large-input peak memory and partial-consumption cleanup.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-006, CON-016, CON-017, CON-033. Cross-cutting synthesis across multiple entries.

## PRO-043

**Structured editing**. Schema-validated edits can rule out malformed source transformations.

Contributors: [22. Scratch](languages/022-scratch.md). Sources: [22](https://github.com/scratchfoundation/scratch-vm).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Versioned symbol/span edit protocol with preconditions. Proposed disposition: **partial**. Cost/residual limitation: Tool schema and context-loading cost. Validation: Reject stale edits and compare payload tokens.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-044. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-044

**Structured tasks**. Child-task lifetimes tied to scopes prevent ordinary unowned task escape.

Contributors: [11. Swift](languages/011-swift.md), [35. Ada](languages/035-ada.md), [86. Occam](languages/086-occam.md). Sources: [11](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0304-structured-concurrency.md), [35](https://www.adaic.org/resources/add_content/standards/22rm/html/RM-9-3.html), [86](https://www.wotug.org/occam/documentation/oc21refman.pdf).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Join/cancel scope before resource teardown. Proposed disposition: **targeted**. Cost/residual limitation: Cancellation coordination and cleanup latency. Validation: Child failure, parent cancellation and escaped-borrow tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-010, CON-020, CON-031. Cross-cutting synthesis across multiple entries.

## PRO-045

**Supervision**. Owned failure relationships make service recovery policies explicit.

Contributors: [65. Elixir](languages/065-elixir.md). Sources: [65](https://hexdocs.pm/elixir/Task.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Library supervisors with restart budgets and idempotency contracts. Proposed disposition: **deferred**. Cost/residual limitation: External duplicate effects and restart storms. Validation: Crash/restart fault injection with observable external actions.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-031. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## PRO-046

**Transaction locality**. Placing operations near transactional data reduces orchestration and round trips.

Contributors: [25. PL/SQL](languages/025-pl-sql.md), [30. ABAP](languages/030-abap.md), [32. Transact-SQL](languages/032-transact-sql.md), [48. (Visual) FoxPro](languages/048-visual-foxpro.md), [99. X++](languages/099-x.md). Sources: [25](https://docs.oracle.com/en/database/oracle/oracle-database/26/lnpls/advantages-pl-sql.html), [30](https://raw.githubusercontent.com/SAP-samples/abap-cheat-sheets/main/01_Internal_Tables.md), [32](https://learn.microsoft.com/en-us/sql/t-sql/language-reference), [48](https://learn.microsoft.com/en-us/previous-versions/visualstudio/foxpro/aa975599(v=vs.71)), [99](https://learn.microsoft.com/en-us/dynamics365/fin-ops-core/dev-itpro/dev-ref/xpp-data/xpp-transaction).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Typed transaction wrappers with commit/rollback obligations. Proposed disposition: **partial**. Cost/residual limitation: Lock duration and host dependence. Validation: Rollback, contention, crash-recovery and parity tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-016, CON-021, CON-034. Cross-cutting synthesis across multiple entries.

## PRO-047

**Workflow**. A short observe-edit-run loop can localize behavioral failures efficiently.

Contributors: [20. Classic Visual Basic](languages/020-classic-visual-basic.md), [26. Logo](languages/026-logo.md), [42. VBScript](languages/042-vbscript.md), [47. Smalltalk](languages/047-smalltalk.md), [54. Bash](languages/054-bash.md), [95. Stata](languages/095-stata.md). Sources: [20](https://learn.microsoft.com/en-us/previous-versions/visualstudio/visual-basic-6/visual-basic-6.0-documentation), [26](https://people.eecs.berkeley.edu/~bh/usermanual), [42](https://learn.microsoft.com/en-us/previous-versions/windows/internet-explorer/ie-developer/scripting-articles/d1wf56tt(v=vs.84)), [47](https://books.pharo.org/), [54](https://www.gnu.org/software/bash/manual/html_node/Shell-Expansions.html), [95](https://www.stata.com/manuals/u.pdf).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Fast check/run CLI, bounded traces, structured diagnostics. Proposed disposition: **targeted**. Cost/residual limitation: Instrumentation and context costs. Validation: Time-to-useful-feedback and whole-task tokens.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: CON-003, CON-013, CON-016, CON-021, CON-028. Cross-cutting synthesis across multiple entries.
