-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.Half.Profiled
import ViveProofs.Renderer.Floating.Adoption
import ViveProofs.Renderer.Floating.Emission
import ViveProofs.Renderer.Floating.Hosted.Optimized
import ViveProofs.Renderer.Floating.Conversion.Signed
import ViveProofs.Renderer.Floating.Conversion.Unsigned
import ViveProofs.Renderer.Floating.Conversion.Truncation
import ViveProofs.Renderer.Floating.Conversion.Order
import ViveProofs.Renderer.Floating.Group.Worker
import ViveProofs.Renderer.Floating.Ambient.MXCSR
import ViveProofs.Renderer.Floating.Ambient.Leaves.Binding
import ViveProofs.Renderer.Floating.Ambient.Formula.Emission

/-!
# VC-007 · IEEE instructions in emitted C

`Ambient.file_leaf` certifies the C definitions of the single ambient
instructions in a selected source program. `Ambient.run_iff` includes
the ordered numerical request and the final environment state. The
unsigned checks implement the exact signed and unsigned integer cast
domains. Rejection preserves the output object and the environment.

`Ambient.Leaves.file_iff` covers the complete set of selected
ambient definitions, including expressions and private helper calls.
`Ambient.Formula.run_iff` relates their C result-pointer effects
to the ordered source provider. The model distinguishes scalar
kinds, scope policies, library requests, optional adjacent FMA
contraction, short-circuit predicates, and staged aggregate
results. `Ambient.Formula.fpLiteral_denotes` establishes exact
transport for every encoding emitted as a constant.

Ambient binary16 casts carry the direction and strict or driver
policy. The reader checks both emitted feature branches and the
surrounding policy markers. `Ambient.Half.run_iff` links the cast
and its host post-state to the declared source provider. A binding
through `ieee.h` and `ieee_half.h` inspects the active feature,
pragmas, size assertion, and representation-copy macros.
`Ambient.Half.denied` characterizes a refusal by the capability
and widening domain, with the caller store and host state preserved.
`Ambient.Half.profiled_iff` supplies a mathematical cast model for
an inspected feature profile. It covers all four rounding modes,
strict and driver mode selection, optional binary32 input flushing,
exact widening, quiet NaN payloads, and saturation or infinity on
overflow. Each completed cast updates the five sticky flags, and
`ordinary` characterizes the absence of an enabled trap.

`Ambient.profiled_iff` applies the four-mode mathematical provider
profile to the parsed C call. It specifies the exact arithmetic
before rounding, allowed NaN encodings, the result-pointer write,
and the five sticky exception flags. `Ambient.masked` establishes
progress with the exceptions masked, including independent flushing
of subnormal inputs and outputs. `Ambient.MXCSR.gate_iff` links the
x86 strict gate to the all-masked gradual nearest profile.
`Ambient.MXCSR.register_return` reconstructs the resulting state
in a 32-bit register with the caller's controls preserved.

`Group.issued_required` follows the private workers reached by
ordinary calls, including their argument routing and result writes.
`Group.Paired.terminates` bounds the entire execution, including
nested calls, using the checked costs at each site. Cyclic control
flow is covered by the prefix and completed-result theorems.

The mixed worker parser recognizes `vv_arg_address(VV_LITERAL(T){x})`
for either 32-bit or 64-bit unsigned carriers. Its physical model
loads `x` into a private cell for one reference argument. The
retention proof covers that input in the child, and the caller's
slot is outside the writeback map of these temporaries.

The mixed call proof relates each surviving C object to its logical
slot, including workers with omitted temporaries. A dead arithmetic
result may have no assignment. In two-result division, the C block
takes operand snapshots, refuses a zero divisor, and stores exactly
the surviving quotient and remainder fields before continuing.

`Vive.Core.Native.FloatingC.inspect?` reads the actual text from the
scalar instruction emitter and validates the operands, operations,
destination and labels. `emitted_step` proves that its execution in
the C model realizes a permitted Core successor for any `IEEEPlatform`.
The input slots must have corresponding C objects and the destination
must be writable and distinct from other homes. The target assumption
covers numerical results of strict floating operations. The analysis
observes the raw result bits and the store.

`certifyFile` checks an entire definition from the prepared lowering of
captured source files. `issued_refinement` and `issued_canonical` give
termination and result agreement for every declared input, with either
permitted or canonical NaNs. `issued_status` covers every finite prefix.

`issued_required` and `required_status` restrict the numerical
assumptions to the primitives in the selected definition. `issued_bits`
proves deterministic results for any platform when the function only
operates on encodings. `Header.linked_refinement` and `linked_reference`
compose these results with the parsed `ieee.h` helpers and their scope
in the rendered C unit, including byte-exact bitcasts and concrete
selection of the library or builtin square root.

For a supplied C translation unit, import
`ViveProofs.Renderer.Floating.Flow.Execution`. The worker proofs
take an image from `Vive.Core.Native.FloatingC.Flow.inspectImage`.
`Flow.certifyFile` also supports word computations, comparisons,
jumps and cycles between floating operations. `Flow.issued_required`
tracks every finite execution prefix and `Flow.Paired.terminates`
proves a fuel bound when all control-flow edges advance. If the
arithmetic consists of integer-to-float conversions, each permitted
result is unique and `Flow.issued_unique` gives deterministic agreement.
`Flow.Optimized.certifyFile` connects such a worker through optimizer
correspondence to the original procedure’s public observations.

`Conversion.certify` recovers a public result formula from its source
worker and also certifies the optimizer and emitted C definition.
`Conversion.signed_iff` uses the typed image from `Group.certifyFile`.
The standard signed integer conversion terminates within the original
instruction count and stores the nearest-even bits in the C result object.
`Conversion.unsigned_iff` establishes the exact integer result and
refusal domain of ceiling and truncation for every binary64 encoding,
using only the scalar C integer model.

For calls to ambient functions and external word providers, `Hosted.certifyFile` reads the selected
call graph and the entire emitted C unit. `Hosted.file_iff` identifies
the possible returns of the source and C worker for each caller state,
including every live argument, the return status, and the final state
of the shared environment. A provider writes each output promised by
the selected exit. `Hosted.file_bits` removes the ordinary
arithmetic premise for callers that delegate all floating arithmetic. `Hosted.bounded` bounds even incomplete traces on an acyclic
call graph with forward control flow.
-/
