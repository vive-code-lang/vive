-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Anchors
import ViveProofs.Inference.Shadowing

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

    For S-INFER-002, `Shadowing.observed_field` specifies field binding
    in the private-input worklist. Before the aggregate type is known,
    the local name already refers to its own untyped cell. -/
