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

/-- A successful lap follows the recorded original edges. Every other outcome
    can leave the copied path at its checked continuation. -/
structure Loop (p : CheckedProc) where
  head : Nat
  first : Nat
  finish : Nat
  latch : Nat
  index : Nat
  limit : Arg
  pcs : List Nat
  nested : Bool
  header : p.code[head]? = some (.step (.cmp .lt (.reg index) limit) first finish)
  back : p.code[latch]? = some (.jump head)
  route : Loops.Route p latch first pcs
  increment : ∃ pc ∈ pcs, ∃ next no, WordUpdate.At p pc index 1 next no

private def at? (p : CheckedProc) (region : Loops.Region) : Option (Loop p) := do
  match test : p.code[region.header]? with
  | some (.step (.cmp .lt (.reg index) limit) first finish) =>
    let [latch] := region.latches.toList | none
    match back : p.code[latch]? with
    | some (.jump dest) =>
      if returns : dest = region.header then
        let path ← Loops.Route.read p latch first region.members.size
        for pc in path.val.attach do
          if let some step := WordUpdate.read? p pc.val then
            if update : step.slot = index ∧ step.delta = 1 then
              guard <| path.val.any fun k => k != pc.val && match p.code[k]? with
                | some (.step op ..) => usesIndex index op
                | _ => false
              return {
                head := region.header, first, finish, latch, index, limit, pcs := path.val
                nested := region.parent.isSome, header := test, back := returns ▸ back, route := path.property
                increment := ⟨pc.val,pc.property,step.yes,step.no,by simpa [update.1,update.2] using step.atPC⟩ }
      none
    | _ => none
  | _ => none

def select (p : CheckedProc) (info : Loops.Info p) : List (Loop p) :=
  info.regions.toList.filterMap (at? p)

/-- Peeling a short dynamic trip needs the exact change on a completed lap.
    Calls may stay in the copied path when they preserve those two words. -/
structure ShortTrip (p : CheckedProc) extends Loop p where
  bound : Nat
  atBound : limit = .reg bound
  advances : Loops.Advances p index head (pcs ++ [latch]) 1
  stable : Loops.keeps p bound head (pcs ++ [latch]) = true

def Loop.short? (loop : Loop p) : Option (ShortTrip p) := do
  let .reg bound := loop.limit | none
  guard loop.nested
  guard <| loop.pcs.all fun pc => match p.code[pc]? with
    | some (.step (.call _ _ args _) ..) => args.all fun i => (p.decl.slots[i]?).any (·.ty == .word)
    | _ => true
  let changes ← Loops.Advances.read? p loop.index loop.head (loop.pcs ++ [loop.latch])
  if unit : changes.val = 1 then
    if atBound : loop.limit = .reg bound then
      if stable : Loops.keeps p bound loop.head (loop.pcs ++ [loop.latch]) = true then
        return ⟨loop,bound,atBound,unit ▸ changes.property,stable⟩
  none

end Vive.Core.StructuredLoop
