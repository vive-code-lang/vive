# Bounded signed shift followup

Independent scratch role while416 qualifies; Root owns selection/compiler/specs
and Conventional commits. Four files contain14 manual histories and2 static
refusals before implementation. No target/compiler run, build, tracked edit or
HEAD action occurred. Physical words are independent literal oracles.

The data domain selects interpretation. Negative-bearing signed data >> means
floor(a/2^count), deliberately distinct from signed / truncating towardzero.
Signed << means checked mathematical a*2^count. Guard carrier overflow and then
the selected nominal interval at every intermediate; later >> cannot undo an
observable failure. Nonnegative data retains its existing unsigned operations,
even when the independently typed count belongs to a negative-bearing domain.

Count is a role constrained to0..63, not a new domain/default or modulo rule.
Its declared numeric type may be signed or nonnegative; evaluate/guard operands
once in order, then require encoded count<=63 as an unsigned word. Negative
signed values encode high words and therefore fail, as do64 and larger words.
Zero data does not waive this guard. Direct negative count literals retain
S_UNSUPPORTED; both-constant invalid converted counts refuse S_CONSTANT. Existing
constant64 controls remain unchanged.

Core/Vive/Core/IR/Word.lean was read only. Its signedShift interprets low width
bits as signed and shifts toward negative infinity, but reduces counts modulo
width; ordinary shl/shr also reduce modulo64. Source must guard0..63 before these
operations. Core's modulo behavior is not the Surface contract.

After that guard, Core SAR64 implements signed right shift. For signed left
shift, form the low shifted word and arithmetic-shift it back by the same count;
require equality to the original encoded operand, then apply the nominal guard.
With0<=count<=63, this recovery test is equivalent to the mathematical product
fitting i64: arithmetic unshift recovers exactly the representable original
interval for that count. It accepts -1<<63=MIN and zero, rejects1<<63 and MIN<<1.
Without the count guard, Core's modulo count can falsely accept invalid cases;
without the nominal guard, Small5<<1 could be wrongly rescued by a later >>1.
This is a reasoning boundary, not a native/compiler theorem or wider-count grant.

CASES distinguishes independently typed counts and unsigned-data behavior,
freezes the isolated right_one(-7)=-4 oracle for an admitted >>1-to-/2 fault,
and checks output publication. CLI semantic large integers use canonical decimal
strings; native/raw Core observations remain uint64 words. Pointer false retains
987654321 and existing value-root false payload is0. A successful API needs no
new C signed carrier or signed-shift implementation-defined cast.

Preserve initial pure scalar signed whole-program eligibility: no records,
outcomes, resources, providers, hosts/views or counts-as-iteration profiles.
No unary~, wider count/modulo semantics, global defaults or new composition is
selected. No performance, whole-agent or native correctness claim follows.

Suggested eventual Conventional fixture subject:
`test(surface): freeze bounded signed shift histories`.
