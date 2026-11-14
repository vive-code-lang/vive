# Checked signed multiplication followup

Independent scratch packet after the qualified #412 scalar slice atfdb4f5184.
Root owns selection, implementation/specs, integration and Conventional commits.
The four Source entries and11 manual histories precede production changes;
NEGATIVES adds exactly two contextual-carrier static refusals. No target/compiler,
Core build, Git/index/HEAD or tracked-file action occurred.

Multiplication uses mathematical signed-i64 operands/results when contextual
nominal intervals are negative-bearing. Literal operands may be outside their
nominal interval but must fit the signed carrier, on either side. Guard carrier
fit, then the nominal result at every intermediate. Thus MIN*0 and MIN*1 pass;
MIN*-1/MAX*2 trap; later*0 or subtraction cannot rescue an earlier failure.
Negative[-9,-2] admits the operation -3*2=-6 without treating literal2 as a stored
Negative value. U64MAX literals remain S_CONSTANT, not signed -1.

CASES explicitly separates mathematical values from independently authored uint64
input/output words. No target computes these oracles. CLI uses selected-domain
semantic decoding and existing exact decimal-string rules; raw Core/build output
remains words. For trap, pointer output987654321 stays unchanged and the existing
value-root false payload is0. Success has the listed physical result and semantic
CLI value. No C int64 ABI or signed-overflow C computation is introduced.

Signed division/modulo/bitwise/shifts remain deferred. Preserve pure-scalar signed
whole-program eligibility and unchanged unsigned-only behavior; no new provider,
record, outcome, host/view/resource/count grant or global default is selected.
Existing Core mul/mulhi and wrapping word corrections suffice without a new ABI.

## Independent algorithm review

For n=2^64, unsigned words A/B and sign flags sa/sb, signed operands are A-sa*n
and B-sb*n. Their product's low word is lo(A*B), while its high word modulo n is
hi(A*B)-sa*B-sb*A. The extra sa*sb*n*n term vanishes in the two-word carrier.
The exact signed product fits one signed word iff that corrected high word equals
the low word's sign extension:0 for low<2^63, otherwise n-1. Correction arithmetic
must wrap as Core words; do not apply Source nominal guards to those internal
corrections or merely check the unsigned high word. This agrees with the Root
proposal. MIN*-1 has nonnegative high0 but negative low and fails; MIN*1 has high
all ones and negative low and passes; MIN*-2 has high1 and low0 and fails.

An independent alternative uses unsigned magnitudes: mag(x)=x for nonnegative x,
otherwise unsigned0-word(x), retaining magnitude2^63 for MIN. Compute magnitude
mul/mulhi; require high0 and magnitude<=2^63-1 for a nonnegative result or<=2^63
for a negative result. Encode a negative result with unsigned0-magnitude, then
apply the same nominal guard. Zero remains0 regardless of the operand sign xor.
This gives the same acceptance criterion; no timing, code-size or optimality
claim is made for either algorithm.

Suggested eventual Conventional fixture subject:
`test(surface): freeze checked signed product histories`.
