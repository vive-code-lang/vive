# Signed domain admission: implementation path

For a domain with a negative lower bound, Surface requires both endpoints to fit a signed 64-bit integer. For example, a domain containing −1 and 2⁶³ exceeds that range. The [signed domain rule](../../surface/spec/SPEC.md#s-numeric-005) defines the arithmetic and word representation. The [signed scalar fixture](../../surface/tests/numeric/signed/README.md) shows the difference between a negative value printed by the CLI and the bits a native caller receives.

The sections below record Shahzad/Codex-SignedDomainReview's source inspection of [the November 14, 2026 compiler](https://github.com/vive-code-lang/vive/tree/573e169d997b958024bb41aa2b0869f7f56c4f91). Its Surface parser accepted only nonnegative domains. At the time the review favored integrating plain-record entries first and proposed how to add signed arithmetic later. The proposed sequence and implementation gaps describe that revision.

## Existing Core mechanisms

[Word semantics](../../core/Vive/Core/IR/Word.lean) provide wrapping arithmetic,
unsigned comparisons, high multiplication, logical shifts and explicit arithmetic
right shift/sign extension. [Signed arithmetic](../../core/std/signed_arithmetic.vive)
already implements checked addition and sign-bit-biased comparison in ordinary
procedures. [Signed divmod](../../core/std/signed_divmod.vive) truncates toward zero;
its minimum/-1 quotient wraps. Do not silently substitute that behavior for
Surface's checked arithmetic. [Signed-word controls](../../core/bench/signed-words/check.py)
exercise extension/shifts/clamp, including portable C; source presence does not
establish a separate independent qualification of signed divmod or checked add.

## Surface work and preserved contracts

- [Parser](https://github.com/vive-code-lang/vive/blob/573e169d997b958024bb41aa2b0869f7f56c4f91/surface/compiler/parser.py) reads negative endpoints then rejects
  them; unary minus is separately rejected. A signed extension needs both paths.
- [Checking](https://github.com/vive-code-lang/vive/blob/573e169d997b958024bb41aa2b0869f7f56c4f91/surface/compiler/checking.py) uses Python // and % for constants.
  Those operations disagree with toward-zero division for negative operands.
- [Lowering](https://github.com/vive-code-lang/vive/blob/573e169d997b958024bb41aa2b0869f7f56c4f91/surface/compiler/lowering.py) assumes unsigned domain guards,
  ordering, underflow, multiplication overflow and logical right shift. Shared
  emission inherits that expression machinery.
- [JSON wire](https://github.com/vive-code-lang/vive/blob/573e169d997b958024bb41aa2b0869f7f56c4f91/surface/compiler/json_wire.py) supports negative big-integer
  encoding but its input decoder admits only unsigned large strings. Standalone
  input validation and [run observation](https://github.com/vive-code-lang/vive/blob/573e169d997b958024bb41aa2b0869f7f56c4f91/surface/compiler/native_driver.py)
  also need an explicit semantic-to-word encoding/decoding contract.
- Existing Core word transport can carry two's-complement bits. This does not
  select the Surface ABI interpretation, storage representation or C signed types.
  Preserve existing unsigned API/output bytes and scalar caller behavior.

The [contextual operation-literal contract](../../surface/tests/numeric/contextual-literals/CONTRACT.md)
is essential: an operand may lie outside its nominal domain. A signed lowering
must not infer a literal's sign only from that contextual domain; otherwise U64_MAX
can be misinterpreted as -1. Retain unsigned packets unchanged. A bounded first
slice could admit signed carrier-range literals outside their nominal domain
while rejecting larger mixed-magnitude constants; this remains a design choice.

## Candidate sequence, not a selected default

First decide negative-bearing domains within [-2^63,2^63-1], preserving current
nonnegative domains through2^64-1 and rejecting a negative-to-U64_MAX combined
interval that one word cannot faithfully represent. A bounded initial slice can
cover literals, checked negation/add/subtract, ordering, explicit conversions,
pure helpers and callable/CLI roundtrips. Multiplication/division/bitwise/shifts
need separate semantics and independent gates rather than inherited assumptions.

Freeze manual extrema/adjacent failures, -1<0, negative-only/nonzero-minimum
domains, minimum negation, intermediate failures before later cancellation,
contextual literals on either side, unsigned-high-to-signed and negative-to-unsigned
refusals, exact JSON values, trap nonpublication and once-only evaluation/cleanup.
Later division must decide rounding, remainder sign, zero and minimum/-1 behavior;
remainder zero is mathematically valid in that last case, while the root numeric
control traps both operators. Later shifts need explicit count and sign rules.

These are required decisions and proposed tests, not new implementation promises,
measured performance or a whole-agent token result. Keep the public type contract
separate from optimization and calling-convention choices in the
[value/transport study](value-use-and-call-transport.md).
