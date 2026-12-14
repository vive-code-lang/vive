-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Blend.Model

namespace Vive.Core.Reference.Library.PackedKey.Blend
open Adapter

private def reader (p : Checked) : Reader world p where
  calculate := Formula.calculate env
  primitive op f m := match op with
    | .load j a i =>
      if h : f.object? a=some false ∧ f.number? i=some (.ref (.var .slot)) then
        some ⟨true,f.set! j (reg .old),m,fun x => by
          have src : readWords ((world x).slots f) a=.ok x.key.data.cells.toSubarray := by
            unfold readWords;rw [(world x).held h.1];rfl
          have idx : readArg ((world x).slots f) i=.ok x.slot.toUInt64 := (world x).arg h.2
          have found : x.key.data.cells[x.slot]?=some x.old := by
            unfold Input.old;rw [getElem!_def,getElem?_pos x.key.data.cells x.slot x.valid]
          dsimp only;rw [OwnerKey.loadCell src idx x.fit,found,Env.put];rfl⟩
      else none
    | .store a i v =>
      if h : f.object? a=some false ∧ f.number? i=some (.ref (.var .slot)) ∧ f.number? v=some (.ref formula) then
        some ⟨true,f.set! a (.object true),m,fun x => by
          have src : liveAt ((world x).slots f) a=.ok (.owner x.key.data.id x.key.data.cells) := (world x).held h.1
          have idx : readArg ((world x).slots f) i=.ok x.slot.toUInt64 := (world x).arg h.2.1
          have val : readArg ((world x).slots f) v=.ok x.value := by
            rw [←formula_eq x];exact (world x).arg h.2.2
          simp only [runOp,src,idx,val,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' x.fit,
            if_neg (Nat.not_le_of_lt x.valid),Env.put];rfl⟩
      else none
    | _ => none

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation Input.spec p q) := do
  let c ← (reader p).check q (row false) (row true) true
  return ⟨c.cost,c.executes⟩
end Vive.Core.Reference.Library.PackedKey.Blend
