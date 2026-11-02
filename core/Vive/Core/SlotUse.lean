import Vive.Core.IR.Program

namespace Vive.Core.SlotUse

def argUses (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

/-- Every slot mentioned by the supported primitive, including read operands.
    Unknown operations are rejected rather than treated as non-writing. -/
def footprint (i : Nat) : Op → Option Bool
  | .boolEq a b => some (a == i || b == i)
  | .host h => some (h.destination == some i || h.reads.contains i)
  | .bin _ d a b => some (d == i || argUses i a || argUses i b)
  | .cmp _ a b => some (argUses i a || argUses i b)
  | .set d a => some (d == i || argUses i a)
  | .divmod q r a b => some (q == i || r == i || argUses i a || argUses i b)
  | .select _ d a b c e => some (d == i || argUses i a || argUses i b || argUses i c || argUses i e)
  | .lookup d _ | .clear d | .drop d => some (d == i)
  | .move a b | .borrowLocal a b | .borrowField a b _ | .readRef a b
  | .len a b | .capacity a b | .take a b | .put a b
  | .compactClose a b | .compactNext a b | .compactNextBack a b
  | .compactKeep a b | .compactLast a b | .slen a b | .scap a b => some (a == i || b == i)
  | .pack d fields | .unpack d fields => some (d == i || fields.contains i)
  | .alloc d a | .init d a | .reserve d a | .shrinkTo d a | .sinit d a => some (d == i || argUses i a)
  | .fromWords d values => some (d == i || values.any (argUses i))
  | .store d a b | .byteStore d a b _ => some (d == i || argUses i a || argUses i b)
  | .load d s a | .byteLoad d s a _ | .octetLoad d s a _ | .borrowCell d s a => some (d == i || s == i || argUses i a)
  | .openSpan d s a b | .openSlice d s a b => some (d == i || s == i || argUses i a || argUses i b)
  | .equalWordSlices d a b | .octetFind d a b _ => some (d == i || a == i || b == i)
  | .exchange s a e => some (s == i || e == i || argUses i a)
  | .swap s a b => some (s == i || argUses i a || argUses i b)
  | .copyWithin s a b c | .smoveWithin s a b c | .srotate s a b c => some (s == i || argUses i a || argUses i b || argUses i c)
  | .extendWithin s a b | .reverseRange s a b => some (s == i || argUses i a || argUses i b)
  | .copyFromSlice buf first stop src => some (buf == i || argUses i first || argUses i stop || src == i)
  | .appendSlice buf src => some (buf == i || src == i)
  | .releaseEmpty s => some (s == i)
  | .shas s a => some (s == i || argUses i a)
  | .sput s a e | .stake s a e => some (s == i || e == i || argUses i a)
  | .smove s a t b => some (s == i || t == i || argUses i a || argUses i b)
  | _ => none

/-- The register occurs in no explicit operand, destination or call window. -/
def disjoint (slot : Nat) : Op → Bool
  | .scalar dst f => dst != slot && !f.inputs.contains slot
  | .countZeros _ dst a => dst != slot && !argUses slot a
  | .call _ _ actuals windows =>
    !actuals.contains slot && !windows.any (fun w => argUses slot w.start || argUses slot w.count)
  | .compactOpen dst buf a | .smask dst buf a =>
    dst != slot && buf != slot && !argUses slot a
  | .sfind dst buf a b =>
    dst != slot && buf != slot && !argUses slot a && !argUses slot b
  | .hash dst key | .hashRef dst key | .equal dst key =>
    dst != slot && key != slot
  | .relateRefs _ dst a b | .compareKeys dst a b =>
    dst != slot && a != slot && b != slot
  | op => footprint slot op == some false

end Vive.Core.SlotUse
