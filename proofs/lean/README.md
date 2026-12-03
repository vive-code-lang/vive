# Vive’s formal specification

A Vive certificate relates an entry’s source definition to the Core graph the compiler selects for it. The reader checks the selected workers, infers their types and verifies the conditions for executing the graph. Start with [`Specification.certifyBrace`](ViveProofs/Specification.lean#L96) for a Surface module in a string, [`Specification.certify`](ViveProofs/Specification.lean#L91) for captured files or [`Specification.certifyPackage`](ViveProofs/Specification.lean#L101) for decoded package units and their retained sources.

## Certify a module

From the repository root, run `make proof` with the [pinned Lean and Lake](lean-toolchain) on your path. Try a one-line Surface module from `proofs/lean/` after building.

```sh
lake env lean --stdin <<'LEAN'
import ViveProofs.Specification
open ViveProofs.Specification

#eval (certifyBrace "module demo; pub id(x:Bool)->Bool { return x; }" "id").isOk
#check Certificate.sound
#print axioms Certificate.sound
LEAN
```

The first query returns `true`. The next two print the theorem with its premises and the axioms it uses. [File examples](CheckExamples.lean) run the reader on a Surface module, a Core entry with a foreign provider and a scheduled worker.

`make proof` builds the library, [audits](AxiomAudit.lean) the transitive axioms of its logical declarations and runs `CheckExamples.lean` and every `checks/*.lean` client. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. `./dev check formal` also [audits](../../core/Audit.lean) every safe declaration in the Core library’s `Vive.*` modules, including private helpers, and public `Vive` declarations in their imports. To save the theorem inventory and axioms, run `python3 scripts/check_lean.py --report /tmp/vive-proofs.json` from the repository root.

## What a certificate guarantees

- [`check_iff`](ViveProofs/Specification.lean#L44) characterizes acceptance after selection. The graph admits a typing for the inferred call plan, its occupancy and unwind masks are faithful, and the reader obtains a resource certificate for the selected dispatch.
- [`Certificate.sound`](ViveProofs/Specification.lean#L115) matches each completed serial Reference run to a run of the expanded source with the same outcome, returned slots and memory. The abstract provider must account for assets, preserve receipts and [match each concrete reply](ViveProofs/Providers.lean) while preserving the relation between host states. The proof requires related initial hosts, typed inputs and enough capacity for the arguments.
- [`Certificate.total_sound`](ViveProofs/Specification.lean#L134) transfers a source proof that every serial run for these inputs reaches an exit satisfying a chosen postcondition. The concrete provider must also offer a reply whenever the abstract provider does. Every linked run reaches a related final state with that postcondition and satisfies the public resource contract.
- [`Certificate.callable`](ViveProofs/Specification.lean#L154) covers the runner’s choice of serial or scheduled execution. Given typed, funded inputs, every completed run satisfies [`Execution.Exit`](ViveProofs/Execution.lean#L52). Both return edges meet their declared slot and loan contracts. The ledger accounts for public holdings and new release receipts, including on faults.

Inspect `certificate.storage` to see the input and return conditions. The reader selects `.frame` whenever the ordinary resource proof applies. A `.scopedPool` entry, such as `scatter`, starts with an empty destination store. A provider must preserve that store across its calls. While the pool is open, each reserved cell has exactly one ticket. Both return edges recover the pool and establish the public frame ledger. [Storage contracts](ViveProofs/Execution/Storage.lean) · [Example](../../core/std/tests/sync/destinations.vive)

The `.sharedPools` contract covers a procedure such as `write` that accepts a view and a ticket from its caller. `Scoped.Available` checks that each passed ticket owns the specified reserved cell in the right pool. The incoming store must hold typed contents and fund both passed and pending payloads. `PoolLedger.accounts` preserves the caller’s credits for every cell held outside the call. Its asset ledger includes the returned frame, pending payloads, pool handles and new release receipts. These conclusions apply to serial execution and to the Reference scheduler. [Input condition](../../core/Vive/Core/Reference/FrameOccupancy/Arena/Scoped/Inputs.lean) · [Exit contract](ViveProofs/Execution/Storage.lean)

The source interpretation uses the frontend’s [lexical expansion](../../core/Vive/Compiler/Correspondence/Values.lean) and the selected Core or archive definitions. Equivalence of the production parser to the full grammar, independent validation of the expansion and proofs for the remaining optimizer rewrites are open. The [scalar C proof](ViveProofs/Renderer.lean) covers validated integer statements. File I/O, the rest of C rendering, downstream compilation and physical providers are trusted.

## Prove a property of an entry

[The division example](../../surface/spec/examples/checked-division.vive) defines quotient and remainder over unsigned 64-bit words. [`Division.specification`](ViveProofs/Examples.lean#L67) proves that after validation both workers terminate in Reference and preserve memory for **every** pair of inputs. Both refuse when `b = 0`. For `b > 0` they return `q` and `r` with `b*q + r = a` and `r < b` in the natural numbers. [Worker proofs](ViveProofs/Examples/Division.lean)

From the repository root, use the [coverage reader](../../core/design/checked-declarations.md) to inspect the certificates that apply.

```sh
./dev coverage surface/spec/examples/checked-division.vive quotient
./dev coverage core/std/tests/sync/results.vive outcomes --waits
```

Read `exports[0].proofs.sourceProgram` for the first query and the top-level result for the second. Each claim lists its assumptions. `proved` means the certificate applies, `conditional` lists additional obligations and `unsupported` identifies the first unmet condition. The exit code describes the query itself.

## Find a language contract

The [obligation inventory](COVERAGE.md) identifies what still needs a proof for each shared contract, named Surface rule and operation. It distinguishes a theorem for one certified artifact from a guarantee for every program in a profile.

Follow a declaration to its exact hypotheses. For a link under `core/Vive/`, import the corresponding `Vive` module directly. The [manifest](../../docs/spec/compatibility.json) lists the profiles and conformance fixtures for each paired clause.

| Clause | Declaration | Scope |
| --- | --- | --- |
| [VC-001 Representation](../../core/spec/SPEC.md#vc-001) · [Surface](../../surface/spec/SPEC.md#vc-001) | [`reachable_integer`](ViveProofs/Arithmetic/Reachability.lean#L40) | At a typed site with valid integer slots, each fixed-width scalar integer operation takes its mathematical step and preserves the domain invariant. [`Packed.eval_eq`](ViveProofs/Arithmetic/Packed/Evaluation.lean#L126) gives the mathematical result of each packed operation. |
| [VC-002 Control flow](../../core/spec/SPEC.md#vc-002) · [Surface](../../surface/spec/SPEC.md#vc-002) | [`diverges_iff`](ViveProofs/Divergence.lean#L110) | A certified translation preserves the possibility of an infinite serial run, including endless jumps. [`blockedTrace_iff`](ViveProofs/Divergence/Stuck.lean#L85) matches finite traces ending in a blocked state. |
| [VC-003 Outcomes](../../core/spec/SPEC.md#vc-003) · [Surface](../../surface/spec/SPEC.md#vc-003) | [`Execution.callable`](ViveProofs/Execution.lean#L185) | Given the certificate and typed, funded inputs, either return edge of the Reference runner satisfies its declared frame. |
| [VC-004 Custody](../../core/spec/SPEC.md#vc-004) · [Surface](../../surface/spec/SPEC.md#vc-004) | [`Ledger.partition`](ViveProofs/Execution/Ledger.lean#L102) | Given a valid initial inventory and release history, each incoming or newly issued owner occurs exactly once across final holdings and new receipts. |
| [VC-005 Loans](../../core/spec/SPEC.md#vc-005) · [Surface](../../surface/spec/SPEC.md#vc-005) | [`Activation.anchored`](ViveProofs/Execution/Frames.lean#L28) | Given the argument’s incoming loan origin, its live projection is attached to that argument in the current frame. |
| [VC-006 Validity](../../core/spec/SPEC.md#vc-006) · [Surface](../../surface/spec/SPEC.md#vc-006) | [`References.close_reuse`](../../core/Vive/References.lean#L408) | In the retained-view model, closing and reallocating a bank invalidates its old view even at an in-bounds offset. |
| [VC-007 Aggregates](../../core/spec/SPEC.md#vc-007) · [Surface](../../surface/spec/SPEC.md#vc-007) | [`aggregate_sound`](../../core/Vive/Core/Reference/FrameOccupancy/Products.lean#L124) | Packing and unpacking products and variants preserve shape and loan origins in a certified Reference frame. |
| [VC-008 Child work](../../core/spec/SPEC.md#vc-008) · [Surface](../../surface/spec/SPEC.md#vc-008) | [`workerIsolation`](ViveProofs/Concurrency/Workers.lean#L132) | With checked partitions, exclusive inputs and valid replies, each changed input byte has a single authorized worker at the writing step. |
| [VC-009 Cancellation](../../core/spec/SPEC.md#vc-009) · [Surface](../../surface/spec/SPEC.md#vc-009) | [`cancel_ack_no_buffer_effect`](../../core/Vive/Reactor.lean#L318) | In the reactor model, a cancel acknowledgement preserves the buffer. [`target_refines`](../../core/Vive/Reactor.lean#L301) settles ownership on an accurately reported completion. |
| [VC-010 Communication](../../core/spec/SPEC.md#vc-010) · [Surface](../../surface/spec/SPEC.md#vc-010) | [`certifiedProgress`](ViveProofs/Concurrency.lean#L194) | In the certified effect network, every interval reaching the interaction limit includes a state enabling all pending channel requests. Local steps are unbounded. |
| [VC-011 Library protocols](../../core/spec/SPEC.md#vc-011) · [Surface](../../surface/spec/SPEC.md#vc-011) | [`assessed_main`](ViveProofs/Protocols.lean#L42) | An assessed scheduler image preserves heap and transaction histories on any finite schedule. At return, each granted transaction has one settlement. [`transaction_prefix`](ViveProofs/Protocols/Reference.lean#L174) covers Reference steps. |
| [VC-012 Public contracts](../../core/spec/SPEC.md#vc-012) · [Surface](../../surface/spec/SPEC.md#vc-012) | [`Translation.definition`](ViveProofs/Packages/Pipeline.lean#L60) | Every selected package instance comes from a checked definition or opaque declaration in an original unit. [`Translation.layout`](ViveProofs/Packages/Pipeline.lean#L52) identifies the nominal layouts. |
| [VC-013 Foreign calls](../../core/spec/SPEC.md#vc-013) · [Surface](../../surface/spec/SPEC.md#vc-013) | [`Implements.execution`](ViveProofs/Providers.lean#L63) | From related initial hosts, if every concrete reply has a matching abstract reply preserving the relation, each completed execution has a matching abstract execution. [`observed_iff`](ViveProofs/HostEntry.lean#L199) connects the public Reference binder, invocation and report. |
| [VC-014 Traversal](../../core/spec/SPEC.md#vc-014) · [Surface](../../surface/spec/SPEC.md#vc-014) | [`Visits.exactly_once`](../../core/Vive/ScopedTraversal.lean#L124) · [`Stores.execute`](ViveProofs/Traversal/Stores.lean) · [scheduled ranges](ViveProofs/Traversal/Scheduled.lean) | A completed positive-width traversal visits every original index once. For a worker at a [recognized byte loop](ViveProofs/Traversal/Stores/Loop.lean) with in-bounds operands, the [scheduler recording](ViveProofs/Traversal/Stores/Segment.lean) contains one store per index through exhaustion, with its address and the byte present immediately after the store. The [nested worker example](checks/StoreTraversal.lean) exercises three slices. Surface `parallel for` remains proposed syntax. |
| [VC-015 Translation](../../core/spec/SPEC.md#vc-015) · [Surface](../../surface/spec/SPEC.md#vc-015) | [`Surface.trace_iff`](ViveProofs/Surface.lean#L197) | With the same policy and provider, the certified expansion and linked Core have the same finite serial traces. Observations omit unconditional jumps, program counters and fault locations. |
| [VC-016 Optimization](../../core/spec/SPEC.md#vc-016) · [Surface](../../surface/spec/SPEC.md#vc-016) | [`Prepared.source_iff`](ViveProofs/Optimization.lean#L40) | A successful alignment preserves serial completions from expanded source to the graph prepared for native emission. [`rendered_step`](ViveProofs/Renderer.lean#L47) relates a validated checked integer C statement to its Reference step under matching storage. |
| [VC-017 Runtime roots](../../core/spec/SPEC.md#vc-017) · [Surface](../../surface/spec/SPEC.md#vc-017) | [`objectRoots_exact`](ViveProofs/Packages/Objects.lean#L123) | For each named worker, the theorem characterizes when the full package plan emits a separate object. [`Translation.traces_iff`](ViveProofs/Packages.lean#L50) identifies the providers that can affect serial execution. |
| [VC-018 Diagnostics](../../core/spec/SPEC.md#vc-018) · [Surface](../../surface/spec/SPEC.md#vc-018) | [`completed_iff`](ViveProofs/Specification/Refinement.lean#L62) | Matched completions distinguish refusal from fault and erase fault text. Diagnostic fidelity and source locations are open. |
| [VC-019 Checking cost](../../core/spec/SPEC.md#vc-019) · [Surface](../../surface/spec/SPEC.md#vc-019) | [`infer_cost`](ViveProofs/Cost/Typing.lean#L62) | For a procedure with `N` instructions and `S` slots, the sparse context solver makes at most `B = max(1, N·(S·(S+2)+2))` predecessor visits and `3B` successor demands. |
| [VC-020 Editions](../../core/spec/SPEC.md#vc-020) · [Surface](../../surface/spec/SPEC.md#vc-020) | [`Closed.entry_congr`](ViveProofs/Grammar/Closure.lean#L108) | Extending a closed grammar while retaining its productions and vocabulary preserves the token language of every original entry. Cross-edition ABI and stored-data compatibility are open. |

## Follow a Surface rule

- [`Grammar.certifyFile`](ViveProofs/Grammar.lean#L62) takes the [Surface EBNF](../../surface/spec/grammar.ebnf), captured files and an entry name. It certifies the compiled entry and a `program` derivation for the file declaring it. [`FileCertificate.origin`](ViveProofs/Grammar.lean#L78) ties the selected implementation to that declaration. [`Grammar.certifyBrace`](ViveProofs/Grammar.lean#L35) accepts a standalone brace module in a string.
- [`Grammar.recognize`](ViveProofs/Grammar/Modules.lean#L88) checks a derivation over the production lexer’s tokens for value modules, mixed modules and indented procedures. It accounts for [adjacent type closers](ViveProofs/Grammar/Angles.lean) and [indentation](ViveProofs/Grammar/Layout.lean). [`DeclaredKeywords.identifier_iff`](ViveProofs/Grammar/Keywords.lean#L87) relates the [identifier rule](../../surface/spec/SPEC.md#s-lex-001) to reserved words and places in scope. [`search_iff`](ViveProofs/Grammar/Search.lean#L77) decides whether the given token list has a derivation, including recursive productions.
- [Type inference](../../surface/spec/SPEC.md#s-infer-003) uses [`inference_iff`](../../core/Vive/Surface/Elaboration/Inference.lean#L278) to decide whether the generated equations, hints and use restrictions have a solution. [`Annotation.certify_iff`](../../core/Vive/Surface/Annotation/Decision.lean#L136) relates supplied annotations to the typing rules for a resolved body. [Inference guide](../../surface/design/inference-proof.md)
- [Word arithmetic](../../surface/spec/SPEC.md#s-numeric-001) and [Boolean expressions](../../surface/spec/SPEC.md#s-expr-001) have independent interpretations. [`WordProcedure.exec`](ViveProofs/Expressions/Reader.lean#L56) proves a certified straight-line word body terminates with the specified value or refusal. [`Boolean.Certificate.history`](ViveProofs/Expressions/Boolean.lean#L368) gives the exact comparison trace of a certified predicate, including short-circuiting.
- [Framed procedures](../../surface/spec/SPEC.md#s-frame-002) and [loans](../../surface/spec/SPEC.md#s-loan-001) specify ports on both exits. [`Frame.Contract.returned`](../../core/Vive/Compiler/Correspondence/Frame.lean#L127) relates a return to its declared occupancy and loan origins. For [module composition](../../surface/spec/SPEC.md#s-module-023), [`Translation.provenance`](ViveProofs/Packages/Pipeline.lean#L117) locates the retained definition of a packaged worker.

## Extend the specification

Choose a clause and profile. State its observable behavior and hypotheses over the compiler’s syntax or machine states, and prove the property for the artifact the compiler selects. For a source example, add a file in `checks/` that loads the maintained source and exercises the reader. Import the proof module from [`ViveProofs.lean`](ViveProofs.lean), link the declaration here, and run `make proof`.

The library also checks the [interval model](ViveProofs/Domains.lean) and [simulation of binary Turing machines by an unbounded two-stack machine](ViveProofs/Turing.lean). The [Lean 4.35 checkpoint](../../docs/vive/19-lean-core.md) records their original verification.
