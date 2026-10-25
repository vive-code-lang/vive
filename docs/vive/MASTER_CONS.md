# MASTER_CONS

This is one of exactly two canonical consolidated findings catalogues. It contains 44 deduplicated mechanism records from the complete numbered audit. Source-specific conditions and provenance are retained in linked dossiers. A qualitative lesson is not evidence that Vive has achieved it.

Definitions below synthesize mechanisms rather than rank languages. Concrete claims are scoped to their source/dialect. Confidence applies to the mechanism; agent-token and comparative-size benefits remain hypotheses. Detailed unresolved evidence is preserved per contributor. Cross-cutting synthesis is identified where several domains contribute.

## CON-001

**Accelerator portability**. Device capabilities, drivers and transfer behavior vary.

Contributors: [87. OpenCL](languages/087-opencl.md). Sources: [87](https://registry.khronos.org/OpenCL/specs/3.0-unified/html/OpenCL_C.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Separate accelerator target and feature manifests. Proposed disposition: **deferred**. Cost/residual limitation: MVP has no GPU implementation. Validation: Per-device compile and behavior matrix.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-008. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-002

**Alias assumptions**. Optimization becomes invalid when alias or layout assumptions are violated.

Contributors: [1. C](languages/001-c.md), [39. Fortran](languages/039-fortran.md). Sources: [1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf), [39](https://gcc.gnu.org/onlinedocs/gfortran/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Safe borrowing plus validated foreign layouts. Proposed disposition: **mitigated**. Cost/residual limitation: Unsafe/FFI remains trusted. Validation: Aliasing and foreign-layout differential tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-001, PRO-004. Cross-cutting synthesis across multiple entries.

## CON-003

**Ambient state**. Unrecorded runtime environment or image state prevents reproducible reconstruction.

Contributors: [47. Smalltalk](languages/047-smalltalk.md). Sources: [47](https://books.pharo.org/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Locked inputs, clean builds, explicit capabilities. Proposed disposition: **mitigated**. Cost/residual limitation: External service state cannot be fully captured. Validation: Clean-room source reconstruction.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-047. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-004

**Boundary trust**. Foreign or trusted declarations can assert guarantees not established by the checker.

Contributors: [3. Python](languages/003-python.md), [18. Rust](languages/018-rust.md), [23. D](languages/023-d.md), [28. Kotlin](languages/028-kotlin.md), [38. Lua](languages/038-lua.md), [68. F#](languages/068-f.md), [84. Nim](languages/084-nim.md). Sources: [3](https://docs.python.org/3/reference/datamodel.html), [18](https://doc.rust-lang.org/reference/destructors.html), [23](https://dlang.org/spec/memory-safe-d.html), [28](https://kotlinlang.org/docs/null-safety.html), [38](https://www.lua.org/manual/5.4/manual.html), [68](https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/discriminated-unions), [84](https://nim-lang.org/docs/destructors.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Small audited wrappers and runtime validation. Proposed disposition: **accepted**. Cost/residual limitation: Some external contracts always remain assumptions. Validation: Fault injection and boundary fuzzing.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-003, PRO-006, PRO-013, PRO-023, PRO-027, PRO-029, PRO-037. Cross-cutting synthesis across multiple entries.

## CON-005

**Cleanup gap**. At-most-once ownership does not itself require successful resource disposal.

Contributors: [5. C#](languages/005-c.md), [18. Rust](languages/018-rust.md). Sources: [5](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/statements/using), [18](https://doc.rust-lang.org/reference/destructors.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Checked obligations plus bounded close attempts and explicit error reporting. Proposed disposition: **mitigated**. Cost/residual limitation: Crash, abort and remote partition are outside the proof. Validation: Resource CFG and close-failure fixtures.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-006, PRO-029. Cross-cutting synthesis across multiple entries.

## CON-006

**Coercion**. Implicit conversion can accept a different computation from the one intended.

Contributors: [6. JavaScript](languages/006-javascript.md), [7. PHP](languages/007-php.md), [14. Visual Basic](languages/014-visual-basic.md), [44. AWK](languages/044-awk.md). Sources: [6](https://tc39.es/ecma262/), [7](https://www.php.net/manual/en/language.types.declarations.php), [14](https://learn.microsoft.com/en-us/dotnet/visual-basic/language-reference/statements/option-strict-statement), [44](https://www.gnu.org/software/gawk/manual/html_node/Records.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Explicit checked casts and uniform scalar types. Proposed disposition: **mitigated**. Cost/residual limitation: Foreign parsing still needs validation. Validation: Conversion boundary and overflow corpus.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-015, PRO-026, PRO-031, PRO-042. Cross-cutting synthesis across multiple entries.

## CON-007

**Complexity**. Interacting features impose nonlocal reasoning and compiler/search cost.

Contributors: [4. C++](languages/004-c.md), [31. Scala](languages/031-scala.md), [36. Lisp](languages/036-lisp.md), [88. PL/I](languages/088-pl-i.md). Sources: [4](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines), [31](https://docs.scala-lang.org/scala3/reference/contextual/index.html), [36](https://www.lispworks.com/documentation/HyperSpec/Body/03_a.htm), [88](https://www.ibm.com/docs/en/SSY2V3_6.1/pdf/lrm.pdf).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Small core, local inference, explicit dictionaries. Proposed disposition: **mitigated**. Cost/residual limitation: Compiler and libraries still require teaching. Validation: Feature budget and diagnostic repair study.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-002, PRO-006, PRO-025, PRO-038. Cross-cutting synthesis across multiple entries.

## CON-008

**Contract limits**. Assertions and local contracts prove only the checked property under assumptions.

Contributors: [64. Eiffel](languages/064-eiffel.md). Sources: [64](https://www.eiffel.org/doc/eiffel/Design_by_Contract_and_Assertions).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Independent tests and explicit proof/assumption labels. Proposed disposition: **accepted**. Cost/residual limitation: Intent and external truth are not fully formalized. Validation: Mutation tests and assumption review.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-007. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-009

**Cycle cost**. Reference counting cannot reclaim arbitrary strong cycles without extra mechanisms.

Contributors: [11. Swift](languages/011-swift.md), [17. Objective-C](languages/017-objective-c.md), [84. Nim](languages/084-nim.md). Sources: [11](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0304-structured-concurrency.md), [17](https://clang.llvm.org/docs/AutomaticReferenceCounting.html), [84](https://nim-lang.org/docs/destructors.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Unique owners and arenas; explicit shared ownership library. Proposed disposition: **mitigated**. Cost/residual limitation: Cyclic shared graphs need weak edges or a collector package. Validation: Cycle and allocation-lifetime tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-006, PRO-019, PRO-044. Cross-cutting synthesis across multiple entries.

## CON-010

**Deadlock**. Synchronized tasks can wait forever despite safe memory access.

Contributors: [10. Go](languages/010-go.md), [86. Occam](languages/086-occam.md). Sources: [10](https://go.dev/ref/spec), [86](https://www.wotug.org/occam/documentation/oc21refman.pdf).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Structured tasks, cancellation, lock-order guidance, timeouts. Proposed disposition: **accepted**. Cost/residual limitation: No general deadlock-freedom claim. Validation: Bounded protocol exploration and timeout tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-024, PRO-044. Cross-cutting synthesis across multiple entries.

## CON-011

**Dialect friction**. A shared language name can hide incompatible semantics and libraries.

Contributors: [80. Modula-2](languages/080-modula-2.md). Sources: [80](https://gcc.gnu.org/onlinedocs/gm2/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Edition, compiler, target and dependency locks. Proposed disposition: **mitigated**. Cost/residual limitation: Foreign dialect versions remain external. Validation: Pinned compatibility fixtures.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-018. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-012

**Domain mismatch**. A specialist execution model cannot be compared directly using general software metrics.

Contributors: [96. SystemVerilog](languages/096-systemverilog.md), [97. VHDL](languages/097-vhdl.md). Sources: [96](https://verilator.org/guide/latest/languages.html), [97](https://ghdl.github.io/ghdl/quick_start/simulation/hello/index.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Preserve domain-specific lessons but omit hardware/VM parity claims. Proposed disposition: **inapplicable**. Cost/residual limitation: HDL synthesis is outside MVP. Validation: Review metric definitions before comparison.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-007, PRO-009. Cross-cutting synthesis across multiple entries.

## CON-013

**Dynamic errors**. Unvalidated dynamic operations defer failures until execution.

Contributors: [3. Python](languages/003-python.md), [15. Ruby](languages/015-ruby.md), [26. Logo](languages/026-logo.md), [38. Lua](languages/038-lua.md), [74. Io](languages/074-io.md). Sources: [3](https://docs.python.org/3/reference/datamodel.html), [15](https://docs.ruby-lang.org/en/master/syntax/methods_rdoc.html), [26](https://people.eecs.berkeley.edu/~bh/usermanual), [38](https://www.lua.org/manual/5.4/manual.html), [74](https://raw.githubusercontent.com/IoLanguage/io/master/README.md).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Static core and validated dynamic boundaries. Proposed disposition: **mitigated**. Cost/residual limitation: Logical behavior still needs tests. Validation: Negative type corpus plus external-input fuzzing.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-011, PRO-013, PRO-023, PRO-039, PRO-047. Cross-cutting synthesis across multiple entries.

## CON-014

**Ecosystem gap**. Language simplicity does not create maintained libraries and deployment tools.

Contributors: [51. ABC](languages/051-abc.md), [57. CHILL](languages/057-chill.md), [60. CLU](languages/060-clu.md), [91. Ring](languages/091-ring.md). Sources: [51](https://homepages.cwi.nl/~steven/abc/), [57](https://www.itu.int/dms_pubrec/itu-t/rec/z/T-REC-Z.200-199311-S!!TOC-HTM-E.htm), [60](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-561.pdf), [91](https://ring-lang.github.io/doc1.24/introduction.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Reuse native libraries and compare a constrained Rust alternative. Proposed disposition: **accepted**. Cost/residual limitation: Bindings and unfamiliar APIs can erase token savings. Validation: Held-out dependency tasks and footprint audit.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-002, PRO-013, PRO-034, PRO-039. Cross-cutting synthesis across multiple entries.

## CON-015

**Global inference**. Nonlocal inference increases invalidation and required editing context.

Contributors: [61. Crystal](languages/061-crystal.md). Sources: [61](https://crystal-lang.org/reference/latest/syntax_and_semantics/type_inference.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Declared public signatures and body-local inference. Proposed disposition: **mitigated**. Cost/residual limitation: Private generic dependencies can still expand work. Validation: Private edit and wide graph incremental checking.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-017. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-016

**Host lock in**. A runtime, vendor platform or application host constrains reach and total cost.

Contributors: [16. MATLAB](languages/016-matlab.md), [19. Delphi/Object Pascal](languages/019-delphi-object-pascal.md), [21. SAS](languages/021-sas.md), [24. Dart](languages/024-dart.md), [25. PL/SQL](languages/025-pl-sql.md), [30. ABAP](languages/030-abap.md), [37. Apex](languages/037-apex.md), [41. Hack](languages/041-hack.md), [50. PowerShell](languages/050-powershell.md), [56. CFML](languages/056-cfml.md), [62. Curl](languages/062-curl.md), [82. MQL5](languages/082-mql5.md), [83. NATURAL](languages/083-natural.md), [92. RPG](languages/092-rpg.md), [95. Stata](languages/095-stata.md), [99. X++](languages/099-x.md). Sources: [16](https://www.mathworks.com/help/matlab/matlab_prog/vectorization.html), [19](https://docwiki.embarcadero.com/RADStudio/Athens/en/Procedures_and_Functions_(Delphi)), [21](https://support.sas.com/documentation/cdl/en/basess/58133/HTML/default/a001290590.htm), [24](https://dart.dev/language/concurrency), [25](https://docs.oracle.com/en/database/oracle/oracle-database/26/lnpls/advantages-pl-sql.html), [30](https://raw.githubusercontent.com/SAP-samples/abap-cheat-sheets/main/01_Internal_Tables.md), [37](https://developer.salesforce.com/docs/platform/salesforce-app-limits-cheatsheet/guide/salesforce-app-limits-platform-apexgov.html), [41](https://docs.hhvm.com/hack/getting-started/tools/), [50](https://learn.microsoft.com/en-us/powershell/module/microsoft.powershell.core/about/about_pipelines), [56](https://docs.lucee.org/), [62](https://www.curl.com/products/), [82](https://www.mql5.com/en/docs/event_handlers), [83](https://documentation.softwareag.com/natural/nat911win/print/pg.pdf), [92](https://www.ibm.com/docs/en/i/7.5.0?topic=specifications-input), [95](https://www.stata.com/manuals/u.pdf), [99](https://learn.microsoft.com/en-us/dynamics365/fin-ops-core/dev-itpro/dev-ref/xpp-data/xpp-transaction).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Explicit host profiles and optional runtime modules. Proposed disposition: **mitigated**. Cost/residual limitation: OS APIs, licenses and services remain constraints. Validation: Clean-machine target/workload setup matrix.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-004, PRO-005, PRO-011, PRO-018, PRO-020, PRO-026, PRO-028, PRO-038, PRO-041, PRO-042, PRO-046, PRO-047. Cross-cutting synthesis across multiple entries.

## CON-017

**Implicit evaluation**. Context-dependent evaluation or expansion hides work and control flow.

Contributors: [8. R](languages/008-r.md), [12. Perl](languages/012-perl.md), [33. Scheme](languages/033-scheme.md), [52. Algol](languages/052-algol.md), [98. Wolfram](languages/098-wolfram.md). Sources: [8](https://cran.r-project.org/doc/manuals/r-release/R-lang.html), [12](https://perldoc.perl.org/perlsyn), [33](https://small.r7rs.org/attachment/r7rs.pdf), [52](https://www.masswerk.at/algol60/report.htm), [98](https://reference.wolfram.com/language/tutorial/Evaluation.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Strict left-to-right evaluation and explicit staging. Proposed disposition: **mitigated**. Cost/residual limitation: Library algorithms can still perform large work. Validation: Evaluation-order and expansion-budget tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-004, PRO-010, PRO-022, PRO-039, PRO-042. Cross-cutting synthesis across multiple entries.

## CON-018

**Inference limits**. Inference with mutation and polymorphism requires restrictions to remain sound.

Contributors: [79. ML](languages/079-ml.md). Sources: [79](https://smlfamily.github.io/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Monomorphic mutable bindings and rank-1 explicit generics. Proposed disposition: **accepted**. Cost/residual limitation: Some annotations remain necessary. Validation: Polymorphic-reference and recursive inference negative cases.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-017. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-019

**Interop friction**. Safe interoperation requires glue, validation and deployment support.

Contributors: [66. Elm](languages/066-elm.md), [89. PureScript](languages/089-purescript.md). Sources: [66](https://guide.elm-lang.org/architecture/), [89](https://book.purescript.org/chapter8.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Generated wrappers with explicit ownership/effects. Proposed disposition: **accepted**. Cost/residual limitation: Wrapper and host costs count in total metrics. Validation: Boundary-inclusive task and footprint measurement.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-012, PRO-041. Cross-cutting synthesis across multiple entries.

## CON-020

**Isolation complexity**. Suspension, actor reentrancy and ownership interact across task boundaries.

Contributors: [11. Swift](languages/011-swift.md). Sources: [11](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0304-structured-concurrency.md).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Task-bound borrows and explicit owner-task protocols. Proposed disposition: **mitigated**. Cost/residual limitation: Async state invariants still require design. Validation: Reentrant callback and suspension tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-044. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-021

**Legacy host**. Host lifecycle and historical dependencies make old applications hard to redeploy.

Contributors: [20. Classic Visual Basic](languages/020-classic-visual-basic.md), [27. COBOL](languages/027-cobol.md), [42. VBScript](languages/042-vbscript.md), [45. ActionScript](languages/045-actionscript.md), [48. (Visual) FoxPro](languages/048-visual-foxpro.md), [63. DiBOL](languages/063-dibol.md), [76. JScript](languages/076-jscript.md), [93. S](languages/093-s.md). Sources: [20](https://learn.microsoft.com/en-us/previous-versions/visualstudio/visual-basic-6/visual-basic-6.0-documentation), [27](https://gnucobol.sourceforge.io/HTML/gnucobpg.html), [42](https://learn.microsoft.com/en-us/previous-versions/windows/internet-explorer/ie-developer/scripting-articles/d1wf56tt(v=vs.84)), [45](https://airsdk.dev/reference/actionscript/3.0/flash/events/EventDispatcher.html), [48](https://learn.microsoft.com/en-us/previous-versions/visualstudio/foxpro/aa975599(v=vs.71)), [63](https://www.synergex.com/language/), [76](https://learn.microsoft.com/en-us/openspecs/ie_standards/ms-es3/8aea05e3-8c1e-4a9a-9614-31f71e679462), [93](https://cran.r-project.org/doc/FAQ/R-FAQ.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Reproducible build inputs and isolated compatibility adapters. Proposed disposition: **mitigated**. Cost/residual limitation: External platform support cannot be guaranteed forever. Validation: Migration and clean-host tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-004, PRO-031, PRO-038, PRO-046, PRO-047. Cross-cutting synthesis across multiple entries.

## CON-022

**Mailbox growth**. Unbounded queues turn load or stale messages into memory and latency growth.

Contributors: [10. Go](languages/010-go.md), [67. Erlang](languages/067-erlang.md). Sources: [10](https://go.dev/ref/spec), [67](https://www.erlang.org/doc/system/ref_man_processes.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Bounded channels and explicit backpressure outcomes. Proposed disposition: **mitigated**. Cost/residual limitation: Budget selection is workload-dependent. Validation: Overload and stale-reply memory tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-020, PRO-024. Cross-cutting synthesis across multiple entries.

## CON-023

**Maturity**. Design goals in evolving projects are weaker evidence than tested guarantees.

Contributors: [55. Carbon](languages/055-carbon.md), [81. Mojo](languages/081-mojo.md). Sources: [55](https://github.com/carbon-language/carbon-lang), [81](https://docs.modular.com/mojo/manual/values/ownership/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Experimental status, version pins, explicit acceptance gates. Proposed disposition: **accepted**. Cost/residual limitation: New compiler maturity will take years. Validation: Regression history, fuzzing and independent audits.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-026, PRO-029. Cross-cutting synthesis across multiple entries.

## CON-024

**Mode drift**. Different semantic or typing modes create inconsistent expectations.

Contributors: [71. Groovy](languages/071-groovy.md). Sources: [71](https://groovy-lang.org/semantics.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: One safe semantics across dev/size/speed profiles. Proposed disposition: **mitigated**. Cost/residual limitation: Backend bugs can still diverge. Validation: Cross-profile differential tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-011. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-025

**Natural language ambiguity**. Familiar words can invite meanings outside a formal grammar.

Contributors: [73. Inform](languages/073-inform.md). Sources: [73](https://ganelson.github.io/inform-website/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Small formal syntax and no silent semantic repair. Proposed disposition: **mitigated**. Cost/residual limitation: New syntax still requires teaching. Validation: Adversarial parse and agent misunderstanding tasks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-011. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-026

**Notation cost**. Dense specialized notation shifts effort into teaching and tokenization.

Contributors: [53. APL](languages/053-apl.md), [75. J](languages/075-j.md), [90. Q](languages/090-q.md). Sources: [53](https://docs.dyalog.com/20.0/files/Dyalog_Programming_Reference_Guide.pdf), [75](https://www.jsoftware.com/help/dictionary/contents.htm), [90](https://code.kx.com/q4m3/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Familiar ASCII syntax and canonical formatting. Proposed disposition: **mitigated**. Cost/residual limitation: Compactness versus clarity remains empirical. Validation: Multiple tokenizer and cold-start trials.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-004, PRO-036. Cross-cutting synthesis across multiple entries.

## CON-027

**Proof cost**. Proof annotations, solver work and assumptions add engineering cost.

Contributors: [94. SPARK](languages/094-spark.md). Sources: [94](https://docs.adacore.com/spark2014-docs/html/ug/en/introduction.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional proof tooling beyond ordinary checked obligations. Proposed disposition: **deferred**. Cost/residual limitation: No full correctness proof in MVP. Validation: Measure annotation and proof-repair effort.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-033. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-028

**Quoting**. Text substitution and re-evaluation can change data into unintended code or arguments.

Contributors: [46. Tcl](languages/046-tcl.md), [54. Bash](languages/054-bash.md). Sources: [46](https://www.tcl-lang.org/man/tcl9.0/TclCmd/Tcl.html), [54](https://www.gnu.org/software/bash/manual/html_node/Shell-Expansions.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Typed process arguments and no implicit eval. Proposed disposition: **mitigated**. Cost/residual limitation: An explicitly invoked shell retains shell semantics. Validation: Adversarial argument and quoting fixtures.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-039, PRO-047. Cross-cutting synthesis across multiple entries.

## CON-029

**Race limits**. Memory safety does not automatically prove race freedom or liveness.

Contributors: [85. OCaml](languages/085-ocaml.md). Sources: [85](https://ocaml.org/manual/5.3/parallelism.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Transfer/share traits and synchronized mutation interfaces. Proposed disposition: **mitigated**. Cost/residual limitation: Unsafe code and protocol liveness remain external. Validation: Race-negative and synchronization tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-030. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-030

**Reentrancy**. External calls or awaits can invalidate state assumptions before completion.

Contributors: [6. JavaScript](languages/006-javascript.md), [11. Swift](languages/011-swift.md), [49. Solidity](languages/049-solidity.md). Sources: [6](https://tc39.es/ecma262/), [11](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0304-structured-concurrency.md), [49](https://docs.soliditylang.org/en/latest/security-considerations.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Effects expose callbacks/awaits; prohibit reentrant access to exclusive borrows. Proposed disposition: **mitigated**. Cost/residual limitation: Logical reentrancy still needs invariants. Validation: Adversarial callback and event-order tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-005, PRO-031, PRO-044. Cross-cutting synthesis across multiple entries.

## CON-031

**Runtime footprint**. Schedulers, collectors, metadata and libraries retain deployment cost.

Contributors: [2. Java](languages/002-java.md), [5. C#](languages/005-c.md), [10. Go](languages/010-go.md), [35. Ada](languages/035-ada.md), [61. Crystal](languages/061-crystal.md), [65. Elixir](languages/065-elixir.md). Sources: [2](https://docs.oracle.com/javase/specs/jls/se24/html/index.html), [5](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/statements/using), [10](https://go.dev/ref/spec), [35](https://www.adaic.org/resources/add_content/standards/22rm/html/RM-9-3.html), [61](https://crystal-lang.org/reference/latest/syntax_and_semantics/type_inference.html), [65](https://hexdocs.pm/elixir/Task.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional runtime components and whole-deployment accounting. Proposed disposition: **mitigated**. Cost/residual limitation: Full database dependencies may dominate. Validation: Native/Wasm dependency and symbol attribution.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-006, PRO-017, PRO-024, PRO-032, PRO-044, PRO-045. Cross-cutting synthesis across multiple entries.

## CON-032

**Safety modes**. Optimization profiles can alter safety checks and observable behavior.

Contributors: [100. Zig](languages/100-zig.md). Sources: [100](https://ziglang.org/documentation/0.14.0/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Checked arithmetic, bounds and resource semantics in every profile. Proposed disposition: **mitigated**. Cost/residual limitation: Optimization may require proof of check elimination. Validation: Identical negative corpus across all profiles.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-014. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-033

**Search cost**. Implicit search, backtracking or rule firing can perform unbounded work.

Contributors: [34. Prolog](languages/034-prolog.md), [58. CLIPS](languages/058-clips.md), [72. Icon](languages/072-icon.md). Sources: [34](https://www.swi-prolog.org/pldoc/man?section=quickstart), [58](https://www.clipsrules.net/Documentation.html), [72](https://www2.cs.arizona.edu/icon/docs/ipd266.htm).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional bounded solver/generator APIs. Proposed disposition: **deferred**. Cost/residual limitation: General search termination is not promised. Validation: Search-budget exhaustion and independent answer checks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-010, PRO-042. Cross-cutting synthesis across multiple entries.

## CON-034

**Semantic traps**. Null, bag, ordering and transaction rules can make valid syntax behave unexpectedly.

Contributors: [9. SQL](languages/009-sql.md), [32. Transact-SQL](languages/032-transact-sql.md). Sources: [9](https://www.postgresql.org/docs/current/queries-table-expressions.html), [32](https://learn.microsoft.com/en-us/sql/t-sql/language-reference).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Explicit option/order semantics and pinned database adapters. Proposed disposition: **mitigated**. Cost/residual limitation: Defra and foreign SQL semantics must be preserved. Validation: Adversarial query and transaction fixtures.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-036, PRO-046. Cross-cutting synthesis across multiple entries.

## CON-035

**Solver cost**. Compact models may require expensive, unavailable or numerically fragile solving.

Contributors: [70. GAMS](languages/070-gams.md). Sources: [70](https://www.gams.com/latest/docs/UG_MAIN.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Optional solver packages with explicit status and budgets. Proposed disposition: **deferred**. Cost/residual limitation: No solver in core or MVP. Validation: Known optima, infeasibility and timeout tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-010. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-036

**Space latency**. Deferred work and retained closures can hide allocation and latency.

Contributors: [40. Haskell](languages/040-haskell.md). Sources: [40](https://www.haskell.org/onlinereport/haskell2010/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Strict evaluation, explicit iterators and bounded task state. Proposed disposition: **mitigated**. Cost/residual limitation: Algorithmic retention still requires profiling. Validation: Peak heap and cold-start measurements.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-035. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-037

**Specialization cost**. Monomorphization and specialization trade execution speed for build work and code size.

Contributors: [4. C++](languages/004-c.md), [29. Julia](languages/029-julia.md). Sources: [4](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines), [29](https://docs.julialang.org/en/v1/manual/performance-tips/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Shared generic ABI with budgeted opt-in specialization. Proposed disposition: **mitigated**. Cost/residual limitation: Dictionary dispatch may cost throughput. Validation: Code-size/throughput/compile-time sweeps.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-006, PRO-040. Cross-cutting synthesis across multiple entries.

## CON-038

**Stack obligations**. Implicit untyped stack effects move composition obligations outside local types.

Contributors: [69. Forth](languages/069-forth.md). Sources: [69](https://forth-standard.org/standard/intro).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Typed calls and explicit parameters. Proposed disposition: **mitigated**. Cost/residual limitation: Backend stacks still need correct lowering. Validation: IR verifier and calling-convention tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-013. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-039

**Target coupling**. ISA, device and OS assumptions reduce source/deployment portability.

Contributors: [13. Assembly language](languages/013-assembly-language.md), [78. Ladder Logic](languages/078-ladder-logic.md). Sources: [13](https://sourceware.org/binutils/docs/as/), [78](https://content.helpme-codesys.com/en/CODESYS%20LD%20FBD/_ldfbd_start_page.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Portable core with explicit target-specific adapters. Proposed disposition: **mitigated**. Cost/residual limitation: Some features remain unavailable on some hosts. Validation: Declared target/capability matrix tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-021, PRO-041. Cross-cutting synthesis across multiple entries.

## CON-040

**Transaction effects**. Retried transactions can duplicate external effects.

Contributors: [59. Clojure](languages/059-clojure.md). Sources: [59](https://clojure.org/reference/refs).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Separate retryable pure updates from external actions. Proposed disposition: **mitigated**. Cost/residual limitation: Distributed exactly-once effects are not guaranteed. Validation: Retry, duplicate-delivery and recovery tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-016. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-041

**Transfer cost**. Isolation and messaging can add copying, serialization and scheduling cost.

Contributors: [24. Dart](languages/024-dart.md). Sources: [24](https://dart.dev/language/concurrency).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Move transfer where valid and measured shared buffers. Proposed disposition: **accepted**. Cost/residual limitation: Cross-host serialization remains necessary. Validation: Transfer-inclusive latency and allocation benchmarks.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-020. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-042

**Unsafe**. Unchecked pointers and lifetime/alias assumptions can invalidate program safety.

Contributors: [1. C](languages/001-c.md), [4. C++](languages/004-c.md), [100. Zig](languages/100-zig.md). Sources: [1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf), [4](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines), [100](https://ziglang.org/documentation/0.14.0/).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Safe checked subset and explicit audited unsafe boundary. Proposed disposition: **mitigated**. Cost/residual limitation: Compiler and foreign code remain in trusted base. Validation: Fuzzing, sanitizer runs and negative lifetime corpus.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-001, PRO-006, PRO-014. Cross-cutting synthesis across multiple entries.

## CON-043

**Unsoundness**. Erased or intentionally unsound types can certify code whose runtime values violate them.

Contributors: [43. TypeScript](languages/043-typescript.md). Sources: [43](https://www.typescriptlang.org/docs/handbook/type-compatibility.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Sound static core plus runtime validation at foreign boundaries. Proposed disposition: **mitigated**. Cost/residual limitation: Soundness proof and implementation validation still pending. Validation: Preservation/progress review and malformed-FFI tests.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-026. Single-entry mechanism; not generalized into an ecosystem-wide claim.

## CON-044

**Visual cost**. Graphical source can increase diff, merge and language-model context costs.

Contributors: [22. Scratch](languages/022-scratch.md), [77. LabVIEW](languages/077-labview.md). Sources: [22](https://github.com/scratchfoundation/scratch-vm), [77](https://www.ni.com/docs/en-US/bundle/labview/page/block-diagram-data-flow.html).

Mechanism/root cause and workload conditions: the contributors share this mechanism; their concrete advantage/limitation paragraphs retain the domain-specific enabling conditions. It is not assumed to apply outside those conditions.

Vive relevance: Readable text source with optional structural views. Proposed disposition: **accepted**. Cost/residual limitation: No visual-first authoring environment in MVP. Validation: Edit/merge task comparisons.

Evidence confidence: qualitative documentation, with contributor-specific gaps retained; no new-language benefit measured. Related/conflicting findings: PRO-009, PRO-043. Cross-cutting synthesis across multiple entries.
