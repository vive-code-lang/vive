-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Authority
import ViveProofs.Exports.BytePrefix
import ViveProofs.Exports.Axis
import ViveProofs.Exports.Executable
import ViveProofs.Exports.Hosted
import ViveProofs.Exports.Peeling
import ViveProofs.Exports.Motion
import ViveProofs.Exports.Conversion.BFloat16
import ViveProofs.Exports.Conversion.Binary16
import ViveProofs.Exports.Conversion.IntegerToF32
import ViveProofs.Exports.Conversion.Order
import ViveProofs.Exports.Floating.Integer
import ViveProofs.Exports.Floating.Tuple.Source
import ViveProofs.Exports.Floating.Hosted.Optimized
import ViveProofs.Exports.Floating.Typed
import ViveProofs.Exports.Floating.Patterns
import ViveProofs.Exports.Floating.Runtime
import ViveProofs.Exports.Floating.SquareRoot
import ViveProofs.Exports.Target

/-! Guarantees for a public C export of one concrete Vive procedure.
    `Exports.emission` traces every successful export. On scalar
    definitions `Exports.certify` also proves observable equivalence
    with the expanded source at the public result pointer.
    `Exports.Axis.exported` gives the minimum allocation and first
    offset for a signed row stride, with refusal on span overflow.
    `Exports.BytePrefix.exported` gives the padded word at an admitted
    index and refusal without publication at or past the end.
    `Exports.Document` establishes the same result for the independent
    lexical interpreter of an original text or file graph.
    `Exports.Conversion.bfloat_widen` and `bfloat_narrow` give the exact
    caller store of public bfloat16 conversions on every input word.
    `Exports.Conversion.integer_to_f32` gives the binary32 encoding of
    any signed or unsigned input word in four explicit rounding modes.
    `Exports.Floating.Hosted.source_iff` identifies the public C
    outcomes of a mixed numerical caller and the selected source
    execution. A single state threads through all numerical and
    external services. External symbol prototypes come from the
    emitted declarations. Failed preflight leaves both that state
    and the caller store intact. Source refusal preserves the caller
    store after effects, and success publishes the typed result.
    `Hosted.optimized_iff` also links an optimized public entry to
    the original source by validating its typed reconstruction.
    The source numerical signatures establish the by-value return
    and physical layout required by the optimizer certificate.
    `Exports.Floating.Tuple.source_iff` links the same numerical
    and external services through a public status or tuple return.
    The scope includes pointer range checks, staged publication,
    refusal before entering the worker, and its final service state.
    `Exports.Floating.linked_reference` gives source equivalence for
    a mixed scalar export and its nested call group linked to the
    reference IEEE primitives.
    `Exports.Floating.linked_forward` gives its bounded return and
    permitted source values under an admitted numerical host.
    `Exports.Floating.permitted_formula_iff` characterizes all source
    results, and `optimized_iff` equates them across distinct formulas
    with a common payload policy.
    `Exports.Floating.public_formula` composes the permitted source
    computation with an independently verified arithmetic expression.
    `runtime_direct` and `runtime_carried` give the bounded result,
    including width refusals, for typed and word-carried operands.
    `Exports.Floating.runtime_iff` and `runtime_forward` instantiate
    this boundary with the active register tests in ieee_control.h. -/
