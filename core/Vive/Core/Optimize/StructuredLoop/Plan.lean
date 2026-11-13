-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Lap
import Vive.Core.SlotUse

namespace Vive.Core.StructuredLoop

private def usesIndex (i : Nat) : Op → Bool
  | .call _ _ args _ => args.contains i
  | .lookup j _ => j == i
  | .set _ a | .load _ _ a | .byteLoad _ _ a _ => SlotUse.argUses i a
  | .bin _ _ a b | .byteStore _ a b _ => SlotUse.argUses i a || SlotUse.argUses i b
  | _ => false

/-- The source contains a direct unit increment. Other steps can still reset the index. -/
def HasIncrement (s : Loops.Spine p) : Prop :=
  ∃ pc ∈ s.pcs, ∃ next no, WordUpdate.At p pc s.index 1 next no

structure Loop (p : CheckedProc) extends Loops.Spine p where
  increment : HasIncrement toSpine

def increment? (s : Loops.Spine p) : Option (PLift (HasIncrement s)) := do
  for pc in s.pcs.attach do
    if let some step := WordUpdate.read? p pc.val then
      if update : step.slot = s.index ∧ step.delta = 1 then
        guard <| s.pcs.any fun k => k != pc.val && match p.code[k]? with
          | some (.step op ..) => usesIndex s.index op
          | _ => false
        return ⟨pc.val,pc.property,step.yes,step.no,by simpa [update.1,update.2] using step.atPC⟩
  none

/-- Peeling a short dynamic trip needs the exact change on a completed lap. -/
structure ShortTrip (p : CheckedProc) extends Loop p where
  trip : Loops.UnitTrip toSpine

def Loop.short? (loop : Loop p) (unit : Thunk (Option (PLift (Loops.UnitTrip loop.toSpine)))) :
    Option (ShortTrip p) := do
  guard <| loop.pcs.all fun pc => match p.code[pc]? with
    | some (.step (.call _ _ args _) ..) => args.all fun i => (p.decl.slots[i]?).any (·.ty == .word)
    | _ => true
  return ⟨loop,(← unit.get).down⟩

end Vive.Core.StructuredLoop
