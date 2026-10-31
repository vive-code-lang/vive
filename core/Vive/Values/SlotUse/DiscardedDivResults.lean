import Vive.Values.SlotUse

namespace Vive.Values.SlotUse

/-- A discarded word may also be assigned by division or by a pure copy. -/
private def permitsDiscard (slot : Nat) : Instr → Bool
  | .step (.divmod _ _ a b) .. => !(argUses slot a || argUses slot b)
  | .step (.set _ a) .. => !argUses slot a
  | .step (.drop _) .. => true  -- Dropping a division result does not read the word.
  | .step op .. => disjoint slot op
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
