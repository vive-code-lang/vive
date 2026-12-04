-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Sparse
import ViveProofs.Ownership.Termination.Aggregate

/-!
# A positive return after shrinking a stored field

The procedure unpacks its receiver at entry. The selected
field decreases, and a terminal pack publishes the smaller
field under the same outer role. The checked arity makes
the extracted local initially vacant.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

variable {g : Checked} {q : CheckedProc}

def packedAt (w : Weight) (root slot : Nat) (d : Domain g q) (field : d.rank = usingSlot w slot) :
    Cut d (usingSlot (enclosed w) root) := fun pc a =>
  match site : (q.code[pc]? : Option Instr) with
  | some (.step (.pack dest [i,j]) y _) =>
    match ret : (q.code[y]? : Option Instr) with
    | some (.ret _) =>
      if ok : dest = root ∧ i = slot ∧ d.done a then
        some ⟨by
          intro s n out live run
          have rank := d.less ok.2.2 live
          rw [field] at rank
          rw [ok.1,ok.2.1] at site
          obtain ⟨_,_,turn,tail⟩ := run.advance site
          obtain ⟨rfl,le⟩ := turn.packed (w := w) site
          rw [←(tail.returned ret).2]
          exact Nat.lt_of_le_of_lt le rank⟩
      else none
    | _ => none
  | _ => none

def ReturnsAt (g : Checked) (q : CheckedProc) (w : Weight) (root arity : Nat) :=
  ∀ args out, args.size = arity → Leaves g q true out 0 (entrySlots q args) → w out[root]! < w args[root]!

abbrev Traces (g : Checked) (w : Weight) :=
  (q : CheckedProc) → (slot pc : Nat) → Effects g q (usingSlot w slot) pc

def boxed? (trace : Traces g w) (q : CheckedProc) (root arity : Nat) :
    Option (PLift (ReturnsAt g q (enclosed w) root arity)) := do
  match site : (q.code[0]? : Option Instr) with
  | some (.step (.unpack src [i,j]) y _) =>
    if ok : src = root ∧ arity ≤ i ∧ i < arity+q.decl.locals.length ∧ i ≠ j ∧ src ≠ i ∧ sameInput q then
      let d := Effects.domain _ (trace q i)
      let ⟨smaller⟩ ← search d (packedAt w root i d rfl) (q.code.size+1) y d.start
      return ⟨by
        intro args out size run
        obtain ⟨rfl,lower,upper,apart,diff,locals⟩ := ok
        let s := entrySlots q args
        have fits : i < s.size := by simpa [s,entrySlots,size] using upper
        have vacant : s[i]! = none := by rw [initialSlot locals,getElem!_neg args i (by omega)]; rfl
        obtain ⟨_,t,turn,tail⟩ := run.advance site
        obtain ⟨rfl,weight⟩ := turn.unpacked (w := w) site fits vacant apart diff
        have result := smaller (d.init t) tail
        change enclosed w out[src]! < w t[i]! at result
        rw [weight,initialSlot locals] at result
        exact result⟩
    none
  | _ => none

end ViveProofs.Ownership.Termination
