# Independent full-word numeric inputs

These Sources and manual decisions precede implementation or execution of the
new candidate. The 34 arithmetic rows are new, independently reasoned values;
the four separate borrowed-host capture rows exercise an existing cleanup path.
Small integer JSON values stay numbers. Larger integer data in CASES use the
selected canonical decimal wire strings; harnesses decode those strings exactly
before passing integer inputs to semantic compiler/native interfaces.

`candidate.vive` exercises identity at u32/JavaScript/sign-bit/word boundaries,
checked addition/subtraction/product, a nonzero domain minimum, exact private
input inference, explicit narrowing and a contextual maximum literal. The
cancellation and zero-after-product entries preserve intermediate failures.
Handwritten `direct-core.vive` uses existing add/mul/mulhi and explicit guards;
it is an independent authoring control, never generated from Surface.

For the adversarial products, 2^32 times 2^32 has high word1/low word0, and
U times U has high U-1/low1. Both low words fit the Source domain and therefore
cannot substitute for the high-product guard. The nearby fitting product is
(2^32-1)^2 = 2^64-2^33+1 = 18446744065119617025. The addition 2^63+2^63
similarly has a wrapped low word0; it must fail rather than publish zero.

`narrow-control.vive` stays entirely within the old declaration ceiling. Capture
both emitter outputs before implementation and require identical bytes after it.
`count-limit.vive` is a separate refusal: admitting a named full-word numeric
domain does not widen the existing count-loop ceiling. Raw operation literal and
collection/provider extent limits stay separately constrained; use their existing
fixtures, not giant native allocation or loop experiments.

The selected identity API literal and its fingerprint are computed from the exact
wire contract before implementation. Context/editor metadata and Surface CLI run
outputs use that same representation. Real JavaScript JSON.parse and BigInt must
check actual tool replies, including recursive unsafe-Number rejection and
fingerprint recomputation. The semantic Emitter still accepts exact Python integer
U; the public CLI instead requires its canonical large decimal string. Unsafe bare
JSON numbers, small numeric strings, floats and noncanonical large strings reject
S_INPUT with exit2. Existing Bool/null/text behavior remains unchanged.

The generated standalone executable's raw Core observation JSON remains the
existing protocol, including raw numeric word payloads. Surface CLI run parses
that protocol exactly and applies Surface wire encoding. This gate makes no
JavaScript-safe claim for a raw Core executable's observation stream, and invents
no source-map input field where the current protocol has none.

`captured.vive` and its authored Core counterpart retain an indexed Row descriptor
while a full-word addition succeeds or fails. The original Store callback trace
is observable; typed Core admission/source/maps carry the cleanup obligations.
Host callbacks do not count clears. This composition adds no host/root authority,
resource profile, getter-purity or deep-snapshot guarantee.

Baseline Core/narrow-control execution, new Source qualification and portable
product fallback are unrun at the input freeze. Run both emitters, O0/O3, plus
confirmed preprocessed fallback selected with -U__SIZEOF_INT128__. Preserve
first failures and actual inactive/unpublished output observations after ABI
review. These finite checks establish no native theorem, numeric default,
full-language completion, whole-agent token, performance or deployment-size win.
