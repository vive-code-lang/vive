# Supported endpoint guards before iteration

The first existing-control admission preflight at `d577ad32a` found that the
endpoint module uses division. Scalar-0 rejects division/remainder; two control
actors refused before candidate implementation. The other main/additional/host
controls passed their admission prerequisites, including the independently
authored main full/selected API scopes. No runtime outcomes were measured.

The [original packet](cases.json) and every original answer stay unchanged.
[The separate correction](corrections.json) replaces only the active endpoint
module with supported addition/subtraction. Its three addition rows are byte-for-
byte identical as JSON values; three new subtraction rows test empty, positive
and underflowing endpoints before an early return. The three original division
runtime predictions are explicitly deferred. Both the old while module and the
candidate division module remain rejection controls for `S_UNSUPPORTED`.

This changes fixture setup and the declared active cohort before implementation.
It grants no division/remainder feature, weakens no existing arithmetic guard,
and preserves every earlier refusal and supported scalar/host expectation.
The effective active cohort has sixty histories; the three deferred division
rows must not be counted as executed or passing. A later arithmetic extension
needs its own independent contract and qualification.

The [failed preflight receipt](../../../docs/research/results/surface-count-iteration/first-control-preflight.json.gz)
and [scope summary](../../../docs/research/results/surface-count-iteration/summary.json)
are retained. These are development admission/API observations, without
Reference/native, tokenizer or general compiler-correctness evidence.

The [corrected prerequisite receipt](../../../docs/research/results/surface-count-iteration/corrected-control-preflight.json.gz)
at `5786c00c5`, using actual Core tools built at `b8998d33d`, passes all
twenty-one Source/API commands with no failed actors. It also confirms both
original division spellings remain unsupported. Its ninety-one Git commands
record the source/tool/fixture checks; they are not runtime observations.
Candidate count iteration was still unimplemented during this prerequisite.
