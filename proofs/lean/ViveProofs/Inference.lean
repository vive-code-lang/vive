-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite
import ViveProofs.Inference.Bodies.Blocks.Aliases
import ViveProofs.Inference.Bodies.Blocks.Body
import ViveProofs.Inference.Bodies.Checking.Frontend
import ViveProofs.Inference.Persistence.Written
import ViveProofs.Inference.Bodies.Replacements.Order
import ViveProofs.Inference.Bodies.Finalization.Program
import ViveProofs.Inference.Bodies.Occurrences.Rows.Order
import ViveProofs.Inference.Bodies.Conversions.Conflict
import ViveProofs.Inference.Bodies.Conversions.Groups.Frontend
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Frontend
import ViveProofs.Inference.Bodies.Conversions.Permutation.Order
import ViveProofs.Inference.Bodies.Conversions.Annotations.Order
import ViveProofs.Inference.Bodies.Records.Term
import ViveProofs.Inference.Bodies.Records.Decision
import ViveProofs.Inference.Anchors
import ViveProofs.Inference.Shadowing
import ViveProofs.Inference.Discovery.Examples
import ViveProofs.Inference.Discovery.Replacement.Finish
import ViveProofs.Inference.Discovery.Conditional.Aliases
import ViveProofs.Inference.Headers.Guarded.Paths
import ViveProofs.Inference.Persistence.Admission
import ViveProofs.Inference.Persistence.Frontend
import ViveProofs.Inference.Templates.Packed
import ViveProofs.Inference.Templates.Original
import ViveProofs.Inference.Templates.Purity.Sites
import ViveProofs.Inference.Templates.Termination

/-! Surface constraint generation for the scalar expression fragment of
    S-INFER-001. The source judgment `Equations` gives each expression
    a result type and an ordered list of requirements on operand types.
    `infer_ground_iff` proves that running the production generator, closing
    its constraints and reading the result succeeds exactly when the
    equations fix these types and all requirements hold. The incoming
    lexical assignments may contain free variables. `infer_value_iff`
    includes the interval requirements of a rigid numeric binder.
    `scalar_context` covers a type variable supplied by the caller.
    `return_iff` gives the source criterion for generating and closing
    the constraints in a single typed return statement.

    The starting point is a resolved expression in `ScalarTerm` with
    ordinary nominal anchors. Public examples in `Inference.Anchors`
    derive the effect of a known operand and rejection of a comparison
    between two unanchored literals. Constant evaluation and the rest of
    declaration admission occur later.

    `Headers.infer_positions` uses a declaration name and a parameter
    or result position as the source identity. Its ground assignments
    interpret the declared headers, imports, record constructors,
    numeric templates and lexical bodies. `Headers.prepare_iff` states
    the source conditions on parameter names, modes, origins and
    result annotations. Given those conditions and one compatible
    derivation with unambiguous calls,
    the production private-input pass returns exactly the written or
    eligible forced types. Preparation itself establishes allocation,
    separation of holes and correspondence with source positions.
    `Headers.infer_order` compares separate preparations of the same
    distinct declarations in different orders, including the
    renumbering of all their slots.

    `Discovery.Conditional.inferred_iff` characterizes the exact
    worklist result for the source-derived guarded equations of
    record fields and propagated Results. Aliases and nested
    monomorphic calls can supply receivers and receive their
    components. A clause on a component fires when all remaining
    assignments agree on the receiver type. The greatest closed
    set of assignments gives the least information on the original
    slots. Given a common solution, `Conditional.obtains_iff`
    identifies the type installed in an eligible hole. Once the
    receivers are anchored, `ground_obtains` uses ordinary
    pointwise lexical equations. `inputs_order` permits any
    reordering of the bodies in one prepared signature table.

    `Headers.Guarded.Has` and `Typed` describe ground nominal typing
    with fields, Result propagation, ordered calls and lexical aliases.
    `WellTyped.equations` derives compatible guarded equations at
    declaration names and parameter positions. `typed_order` gives
    allocation-independent answers with just one such typing.
    When every read has a determined receiver providing the selected
    member, `typed_principal` proves that choosing a type for each free
    discovery class generates exactly all joint source typings.
    `Anchored.covered` gives a path criterion for this case.
    `Persistence.restored_authored` carries the answers through the
    ordinary frontend of a restored module graph. `Published.exact`
    identifies the final environment signature of any fully settled
    monomorphic declaration with its header in every ground typing.

    For S-INFER-001/002/004, `Discovery.inferred_iff` proves that
    the production worklist determines an original input or result slot
    exactly when the prepared annotations and all lexical body equations
    force its type. The source profile covers literals, names, unary
    and binary operators, calls whose heads are independent of context,
    aliases, typed bindings, guards, loops and returns. A fallible launch
    introduces the worker result type and await reads that slot. A call can be a
    procedure, record constructor, conversion, numeric template or packed lane operation.
    `Discovery.pick_installed` derives the two omitted inputs of a
    helper returning `pick(flag,x)` from the fixed Bool parameter and
    the binder-valued result. The theorem permits recursion and
    requires a common solution. `Discovery.order_independent` varies the order of the
    bodies with the same prepared signatures. `Discovery.call_alias`
    follows an input through local aliases into another helper.

    `Discovery.private_inputs` carries these facts into the original
    store. Each eligible hole obtains its type exactly when the source
    forces it. `Discovery.privateInputs_correct` gives the installation
    policy independently of the body profile. For the current typed CPU
    interpretation of S-INFER-008/009, `Discovery.resource_input_iff`
    requires an original private view slot, the exact prepared nominal
    and its consuming finalizer with a scalar Result. It describes a
    resource hole initially independent of the other slots. The
    ordinary body checks follow this pass. `Persistence.contracts_iff`
    characterizes the exact pre-body decision in terms of the specified
    source answers. `Persistence.checkProgram_policy` ensures the
    final ordinary signatures satisfy the private resource-view and
    omitted copyable result policies, for all body forms.

    `Persistence.statements_keep` covers all successful statement
    traversals, including task scopes. Each model after the traversal
    satisfies the initial equations. `Persistence.solve_keeps`
    includes defaults and operation checks. For every authored name
    outside the reserved instance namespace, `Persistence.checkPrepared_result`
    shows the return type supplied to body generation agrees with
    the emitted result. `Persistence.checkProgram_output` carries the
    source-position answers into each successfully checked function
    across the entire instance queue. Its premise is a compatible
    source derivation with unambiguous call heads.

    `Templates.headers_iff` characterizes production numeric header
    collection by the resolved declarations, including visibility
    of fixed scalar positions and intrinsic Bool. `Templates.collected`
    locates each plan in its source unit. `Templates.instantiate_iff`
    specifies the exact lexical substitution, and `Templates.specialize`
    proves existence with the requested nominal argument at all
    binder positions before ordinary body checking. These authored
    plans supply the positional model in `Templates.checkProgram_output`.

    `Templates.Lexical.collect_iff` characterizes all of template
    collection from source. The declaration rules cover each
    signature, the lexical references in each body, and the argument
    contracts of direct ordinary helpers. Exported schemes must admit
    a full derivation of binding scopes and terminal control flow.

    `Templates.checkPrepared_finite` proves the actual specialization
    queue ends, with a checked result or a diagnostic, whenever the
    ordinary compiler reaches it. `Templates.checkProgram_instances`
    traces the queue of every successfully checked module. Each request
    has a declared numeric argument uniquely determined by its solver
    equations. `Report.workers` gives the emitted worker count and order
    from the distinct declaration and argument pairs. `Report.origin_iff`
    connects the final origin table to the complete ordered list of
    requesting sites. `Complete.same_worker` states the precise sharing
    rule. The claims cover every accepted body form.

    `Templates.Purity.accepts` identifies the remaining obligations
    after the ordinary compiler generates the closed rows. Every
    checked function reachable from a worker or ordinary helper
    of an exported scheme must satisfy the scalar purity policy.
    `Templates.Purity.checkPrepared_reachable` follows the actual
    procedure annotations and excludes lexical task scopes.
    `Templates.checkPrepared_exports` describes the public signature
    table and its source references, including unused schemes.
    `Templates.checkPrepared_scheme_name` and `Exports.unique` give
    exact membership and uniqueness of the emitted names.

    `Discovery.Replacement.finishScan_iff` characterizes the batch
    of unresolved replacements at the end of a discovery round.
    Given allocated endpoints and a common assignment, the new
    answers are the forced scalar or copyable aggregate types.
    Existing answers come from the independently acquired contracts.
    This batch result takes the recorded pairs as input.

    For S-INFER-002, `Shadowing.observed_field` specifies field binding
    in the private-input worklist. Before the aggregate type is known,
    the local name already refers to its own untyped cell. -/
