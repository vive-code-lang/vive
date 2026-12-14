-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Operations

namespace Vive.Core.Reference.Library.MapDisjoint
open Adapter
open Sparse.Occupancy (total)

private theorem scalar_eq {a b : Nat} (ha : a<UInt64.size) (hb : b<UInt64.size) :
    (a.toUInt64==b.toUInt64)=(a==b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' ha,UInt64.toNat_ofNat_of_lt' hb]

private def active : Phase → Bool
  | .check .done | .fill .done => false
  | _ => true

private theorem within {k : Phase} (h : ∀ b, k≠.start b) (x : Group k) :
    IR.Cmp.lt.eval x.val.i.toUInt64 x.val.width.toUInt64=active k := by
  have sz : x.val.width.toUInt64.toNat=x.val.width := UInt64.toNat_ofNat_of_lt' x.val.valid.keysFit
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,x.val.index,sz]
  cases k with
  | start b => exact (h b rfl).elim
  | missing => exact decide_eq_true x.property.2.1
  | check v | fill v =>
    cases v
    · exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_eq (show x.val.i=x.val.width from x.property.2).symm))
    · exact decide_eq_true x.property.2.1
    · exact decide_eq_true x.property.2.1

def reader (p : Checked) (k : Phase) : Reader (world k) p where
  primitive := primitive k
  compare op a b := match k,op,a,b with
    | .start same,.eq,.ref .countKeys,.ref .countValues => some ⟨same,fun x =>
        (scalar_eq (Side.keys.fit x.val) (Side.values.fit x.val)).trans x.property⟩
    | k,.lt,.ref .index,.ref .width =>
      if h : k≠.start false ∧ k≠.start true then
        some ⟨active k,within (fun b => by cases b;exact h.1;exact h.2)⟩
      else none
    | _,_,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .index,.lit n =>
      if h : n=1 then some ⟨.ref .next,fun x => by subst n;exact (UInt64.ofNat_add x.val.i 1).symm⟩ else none
    | _,_,_ => none

end Vive.Core.Reference.Library.MapDisjoint
