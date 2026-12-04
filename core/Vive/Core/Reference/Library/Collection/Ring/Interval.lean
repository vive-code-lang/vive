-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.History

/-! Each successful iterator command retires exactly
    one endpoint. No index can be visited again during
    the same traversal, regardless of the choice of ends. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

namespace State
variable (s : State false)
def span := s.req.hi-s.req.lo
def within_ (i : Nat) := s.req.lo≤i ∧ i<s.req.hi
def positions (xs : List Edit) := (s.log xs).map Prod.fst
theorem active (x : Edit) : s.ready x ↔ 0<s.span := by
  change s.req.lo<s.req.hi ↔ 0<s.req.hi-s.req.lo;omega
theorem advanced (x : Edit) (v : s.ready x) :
    (s.move x).span+1=s.span ∧ s.within_ (s.pos x) ∧
      ∀ j,(s.move x).within_ j → s.within_ j ∧ j≠s.pos x := by
  have t : s.req.lo<s.req.hi := v
  have lo : (s.move x).req.lo=(if x.side then s.req.lo else s.req.lo+1) := by
    rw [move,dif_pos v]
    change (s.visit x v).after.lo=_
    rw [Visit.low_];change (s.request x).lower (.iter x.side)=_
    cases x.side <;> rfl
  have hi : (s.move x).req.hi=(if x.side then s.req.hi-1 else s.req.hi) := by
    rw [move,dif_pos v]
    change (s.visit x v).after.hi=_
    rw [Visit.high_];change (s.request x).upper (.iter x.side)=_
    cases x.side <;> rfl
  have at_ : s.pos x=if x.side then s.req.hi-1 else s.req.lo := by
    change (s.request x).pos (.iter x.side)=_
    cases x.side <;>rfl
  simp only [span,within_,lo,hi,at_]
  cases x.side <;> simp only [Bool.false_eq_true,↓reduceIte] <;> refine ⟨by omega,by omega,fun _ _=>?_⟩ <;>omega
theorem bounded (xs : List Edit) : (s.positions xs).length=min s.span xs.length ∧
    (s.positions xs).Nodup ∧ (∀ i∈s.positions xs,s.within_ i) := by
  induction xs generalizing s with
  | nil=>simp [positions,log]
  | cons x xs ih=>
    obtain ⟨len,nodup,contained⟩:=ih (s.move x)
    by_cases h : s.ready x
    · obtain ⟨span_,v,rest⟩:=s.advanced x h
      have log_ : s.positions (x::xs)=s.pos x::(s.move x).positions xs := by simp [positions,log,update,if_pos h]
      rw [log_]
      refine ⟨by simp only [List.length_cons,len];omega,?_,?_⟩
      · refine List.nodup_cons.mpr ⟨?_,nodup⟩
        exact fun e=>(rest _ (contained _ e)).2 rfl
      · intro i mem
        rcases List.mem_cons.mp mem with rfl | e
        · exact v
        · exact (rest _ (contained _ e)).1
    · have zero : s.span=0 := Nat.eq_zero_of_not_pos (mt (s.active x).mpr h)
      have eq : s.move x=s := dif_neg h
      rw [eq] at len nodup contained
      have log_ : s.positions (x::xs)=s.positions xs := by simp [positions,log,update,if_neg h,eq]
      rw [log_];exact ⟨by simpa [zero] using len,nodup,contained⟩
theorem fixed (p : State true) (xs : List Edit) :
    (p.final xs).req.lo=p.req.lo ∧ (p.final xs).req.hi=p.req.hi := by
  induction xs generalizing p with
  | nil=>exact ⟨rfl,rfl⟩
  | cons x xs ih=>
    obtain ⟨a,b⟩:=ih (p.move x)
    rw [final,a,b,move];split
    · rename_i h
      change (p.visit x h).after.lo=_ ∧ (p.visit x h).after.hi=_
      rw [Visit.low_,Visit.high_];exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
end State
end Ring

end Vive.Core.Reference.Library.Collection
