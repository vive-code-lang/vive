import Vive.Values.IR

namespace Vive.Values.SlotUse

def argUses (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

/-- Every slot mentioned by the supported primitive, including read operands.
    Unknown operations are rejected rather than treated as non-writing. -/
def footprint (i : Nat) : Op → Option Bool
  | .bin _ d a b => some (d == i || argUses i a || argUses i b)
  | .cmp _ a b => some (argUses i a || argUses i b)
  | .set d a => some (d == i || argUses i a)
  | .divmod q r a b => some (q == i || r == i || argUses i a || argUses i b)
  | .select _ d a b c e => some (d == i || argUses i a || argUses i b || argUses i c || argUses i e)
  | .lookup d _ | .drop d => some (d == i)
  | .move a b | .borrowLocal a b | .borrowField a b _ | .readRef a b
  | .len a b | .capacity a b | .take a b | .put a b
  | .compactClose a b | .compactNext a b | .compactNextBack a b
  | .compactKeep a b | .compactLast a b | .slen a b | .scap a b => some (a == i || b == i)
  | .pack d fields | .unpack d fields => some (d == i || fields.contains i)
  | .alloc d a | .init d a | .reserve d a | .sinit d a => some (d == i || argUses i a)
  | .fromWords d values => some (d == i || values.any (argUses i))
  | .store d a b | .byteStore d a b _ => some (d == i || argUses i a || argUses i b)
  | .load d s a | .byteLoad d s a _ | .borrowCell d s a => some (d == i || s == i || argUses i a)
  | .openSpan d s a b | .openSlice d s a b => some (d == i || s == i || argUses i a || argUses i b)
  | .exchange s a e => some (s == i || e == i || argUses i a)
  | .swap s a b => some (s == i || argUses i a || argUses i b)
  | .releaseEmpty s => some (s == i)
  | .shas s a => some (s == i || argUses i a)
  | .sput s a e | .stake s a e => some (s == i || e == i || argUses i a)
  | .smove s a t b => some (s == i || t == i || argUses i a || argUses i b)
  | _ => none

/-- A discarded word may be assigned by division or by a pure copy. A call
    may observe its actuals and either bound of a byte window. -/
private def permitsDiscard (slot : Nat) : Instr → Bool
  | .step (.divmod _ _ a b) .. => !(argUses slot a || argUses slot b)
  | .step (.set _ a) .. => !argUses slot a
  | .step (.scalar dst f) .. => dst != slot && !f.inputs.contains slot
  | .step (.countZeros _ dst a) .. => dst != slot && !argUses slot a
  | .step (.call _ _ actuals windows) .. =>
    !actuals.contains slot && !windows.any (fun w => argUses slot w.start || argUses slot w.count)
  | .step (.compactOpen dst buf a) .. | .step (.smask dst buf a) .. =>
    dst != slot && buf != slot && !argUses slot a
  | .step (.sfind dst buf a b) .. =>
    dst != slot && buf != slot && !argUses slot a && !argUses slot b
  | .step (.hash dst key) .. | .step (.hashRef dst key) .. | .step (.equal dst key) .. =>
    dst != slot && key != slot
  | .step (.relateRefs _ dst a b) .. | .step (.compareKeys dst a b) .. =>
    dst != slot && a != slot && b != slot
  | .step op .. => footprint slot op == some false
  | _ => true

/-- External formals remain observable. Consider each local division result once. -/
def discardedDivResults (p : CheckedProc) : List Nat := Id.run do
  let mut candidates := []
  for instr in p.code do
    if let .step (.divmod q r ..) .. := instr then
      for slot in [q, r] do
        if p.decl.args.length ≤ slot && !candidates.contains slot then
          candidates := slot :: candidates
  return candidates.filter fun slot => p.code.all (permitsDiscard slot)

end Vive.Values.SlotUse
