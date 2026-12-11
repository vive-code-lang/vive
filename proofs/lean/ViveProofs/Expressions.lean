-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Reader
import ViveProofs.Expressions.Wrapping
import ViveProofs.Expressions.Boolean
import ViveProofs.Expressions.Structured
import ViveProofs.Expressions.PublicDomains
import ViveProofs.Expressions.Document
import ViveProofs.Expressions.Hosted
import ViveProofs.Expressions.Packages
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.Resources
import ViveProofs.Expressions.Results
import ViveProofs.Expressions.Execution
import ViveProofs.Expressions.Classification
import ViveProofs.Expressions.History
import ViveProofs.Expressions.Behavior
import ViveProofs.Expressions.Requests
import ViveProofs.Expressions.Progress
import ViveProofs.Expressions.Packages.Capture

/-! VC-001, VC-002, VC-008, VC-015 and S-EXPR-001. Start with an authored
    statement body and the selected Core worker.

    * `Behavior.Values.guarantee` and `Behavior.Owned.guarantee`
      equate every observable behavior of an admitted source invocation
      with that of its deployed worker. Finite observations carry their
      complete native receipt history and world, including on refusal,
      fault, blockage and a request before its reply. Infinite runs
      carry their complete ordered receipts. There is always a common
      maximal behavior, unique when the provider is single-valued.
      The resource theorem checks that no suspended caller holds
      resources to release on a fault.
    * `Expressions.Execution.selected_iff` compares individual
      lexical transitions with the results of the selected worker.
      `Lexical.SmallStep.Tick` enters a callee, unfolds a loop or
      continues a suspended expression. `SmallStep.finite` proves
      agreement with the fuelled source evaluator at completion.
      `SmallStep.Diverges` requires one infinite path of transitions.
    * `History.compiled_iff` equates the entire ordered sequence of
      native operations on a divergent invocation. Each receipt holds
      the leaf, prepared slots, memory, reply and surrounding host
      states. `History.forward` and `backward` match individual infinite
      runs. Their common history is a finite list followed by silence
      or an infinite stream. `History.replacement` replays that history
      on another certified deployment exactly when its provider admits
      the recorded calls.
    * `Expressions.Results.Certificate.source` proves the declared
      nominal result domain directly from the source program. The
      lexical proof checks assignments, scopes, loop transfers,
      propagated errors and joined values, and discharges recursive
      callee assumptions by induction on source execution. Every
      successful scalar lies in its signed or unsigned interval.
      Products and tagged alternatives carry the declared fields and
      canonical padding. `Certificate.compiled`, `Certificate.hosted`
      and `Manifest.compiled` transfer the result through the selected
      worker and the corresponding deployment assumptions.
    * `Convergence.certify` checks a call order over the lexical
      declarations. Counted loops consume the saved cursor's finite
      range after each continuing iteration. The rank checks cover
      interval narrowing, updates to mutable cursors, and labelled
      loops. When the cursor depends on a call, `Termination.Contracts`
      checks the supplied lexical definitions against postconditions.
      The UTF-8 scan uses a packed window that always consumes a
      positive count within the remaining input on success.
      `Convergence.Ranked.finite`
      excludes every infinite path under arbitrary grants and partial
      providers. `total` gives a result for admitted inputs with
      responsive providers. `stable` gives an instruction budget after
      which the closed reference worker always returns the same result.
    * `Classification.predict` computes a proof of the exact result
      or divergence for a pure lexical invocation. Revisiting a loop
      state witnesses an infinite path. `classify` checks every input
      in a proposed finite table against its declared domain.
      `Complete.compiled` transfers the table to the selected worker.
      A `Counterexample` includes a well-typed packet on which the
      source and compiled executions both diverge.
    * `Expressions.Resources.source_iff` and `files_iff` cover
      ownership, grants and host records. `Text.program` interprets
      typed declarations under their original names. For calls to
      opaque helpers, `Text.read` obtains the framed supplier graph
      through a separate compiler replay of the same documents and
      imports using whole-program correspondence. `Resources.Protocol.compiled_iff`
      matches possible faults, blocked requests and infinite execution
      under the typed roles of the text. `HostContracts.compiled_iff`
      checks native word contracts against their source declarations.
      A completed source invocation and the selected worker agree on its return edge,
      public values, final memory and host state. The initial frame
      and native replies satisfy the deployed declaration types.
    * `Expressions.Components.source_iff` starts with client and
      provider text and their import bindings. `Components.files_iff`
      takes a standalone document, including a mixed module with
      value and place procedures. Both cover labelled providers with
      loops, nested calls, borrowed windows and conditional outputs.
      `shared_text` and `shared_files` compare validated compilations
      whose captured documents and imports agree. `hosted_iff`
      includes stateful replies from the declared native leaves.
      `Lexical.Borrowed.ProviderProof.source_iff` exposes the complete
      word frame of a supplied procedure directly.
    * `Expressions.Packages.text_iff` starts with local source text,
      the resolved manifest and imported dependency archives. It
      uses the original typed values and public layouts before the
      producer lowers them. `shared_manifest` compares two validated
      deployments under the same dependencies and source documents.
      `Expressions.Packages.source_iff` covers linked package values
      whose callers supply the declared parameter types. On a split
      exit the status identifies the constructor and its named output
      positions reconstruct the result packet. All other outputs are
      vacant. A checked call re-establishes its callee's input contract.
    * `Expressions.Clients.hosted_iff` covers native word calls with
      arbitrary host state. Its premise on replies follows from
      `HostFrame.conforms_of_supplies`. `Clients.recorded_iff` tracks
      the resulting host log, and `Clients.replay_iff` compares the
      executable source and Reference drivers under a functional host.
    * `Expressions.Clients.source_iff` interprets a supplied library
      from its own declared statements and typed outcome protocol.
      The source client calls these implementations in lexical order,
      with the same final result and memory as combined compilation.
    * `Expressions.Views.Certificate.locality` gives the effect of
      a compiled invocation on any memory agreeing at its readable
      positions. The same edits are confined to its writable views.
      `Lexical.Borrowed.Certificate.exchange` allows two independent
      invocations to exchange order with the same results and memory.
    * `Expressions.Views.text_iff` and `files_iff` cover word spans
      and byte views, checked windows, and task scopes under serial
      Reference admission. `Lexical.Task.queue_iff` gives the launch,
      worker order, and join outcome. Reads and calls carry the current
      memory through their requests. `Borrowed.Program.Run.enough`
      recovers the source trace, result and final memory. A completed
      worker returns every supplied descriptor to its original place.
    * `Expressions.Document.text_emits_iff` and `files_emits_iff` relate
      the lexical program of a certified module to ordinary compilation,
      root selection and Reference execution for every input. Each result
      lane agrees, including the tag and inactive padding of an outcome.
      `Shape.product_iff` and `Shape.choice_iff` describe these values.
      `Arms.run_iff` specifies selection and snapshots in pattern bindings,
      statement matches and record unpacking.
      `Propagation.cases_of_input` and `Scalar.propagate_error` forward
      the exact error through `?`, including a change in result width.
      `text_iff` and `files_iff` specialize to scalar signatures.
      `Lexical.Block.preserves` protects shadowed bindings and saved
      loop state. `Block.count_iff` and `Count.Scan.indices` describe
      the sequence of visits below a captured endpoint.
      `Lexical.Domain.converts` checks mathematical representability,
      and the `SignedWord` lemmas characterize overflow, shifts and
      truncating divmod for S-NUMERIC-005 through S-NUMERIC-009.
    * `Expressions.structuredProgram` links calls between lexical blocks.
      `Lexical.ProgramCertificate.emits_iff` relates the source call tree
      to the selected worker for every result and refusal.
    * `Expressions.Structured.returns` relates finite executions of
      lexical blocks to Reference, including while loops with nested
      bindings, break, continue and ordinary refusal.
    * `Expressions.WordProcedure.exec` interprets names, literals,
      bindings, assignments, unary negation and 15 binary word operators.
      Each operator resolves its own checked or wrapping behavior. Entry
      guards check the declared unsigned parameter domains.
    * `Expressions.Boolean.Certificate.history` gives the exact comparison
      trace for a validated condition. `Expressions.Boolean.Certificate.exec`
      relates its short-circuit result to execution of the selected worker.

    The arithmetic result requires the compiler’s expression certificate.
    The predicate result uses a structural check of the selected branches.
    Both evaluate parsed and resolved Surface syntax directly. -/
