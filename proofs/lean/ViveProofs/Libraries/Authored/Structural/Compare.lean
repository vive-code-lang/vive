-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Structural.Scalars

/-! Word and octet order codes classify their mathematical unsigned
    values. Equality has the same truth condition on either channel. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Structural
open Reference Reference.Library IndexedSort
open StructuralKeys (Plan Relation)

namespace Scalars
open Collection
variable {byte shared : Bool}
abbrev num := IndexedSort.Keys.value

private theorem order (x y : Value) : num x ≤ num y ↔ (plan byte).order.le x y := by
  cases byte <;> change _ ↔ ((num x).toNat : Int) ≤ (num y).toNat <;>
    rw [UInt64.le_iff_toNat_le,Int.ofNat_le]
private theorem same (x y : Value) : (num x == num y)=(plan byte).same x y := by
  apply Bool.eq_iff_iff.mpr
  cases byte <;> change _ ↔ ((Int.ofNat (num x).toNat) == Int.ofNat (num y).toNat)=true <;>
    simp only [beq_iff_eq,Int.ofNat.injEq,UInt64.toNat_inj]

abbrev encode (r : Structural.Pair (plan byte)) := values r.toInput r.other
def left (shared : Bool) (r : Structural.Pair (plan byte)) := Collection.value (encode r) (parameter byte shared "left")
def right (shared : Bool) (r : Structural.Pair (plan byte)) := Collection.value (encode r) (parameter byte shared "right")
def a (r : Structural.Pair (plan byte)) := evaluate (encode r) (number byte "left")
def b (r : Structural.Pair (plan byte)) := evaluate (encode r) (number byte "right")
def both (r : Structural.Pair (plan byte)) := #[some (left false r),some (right false r)]
def fields (shared : Bool) (r : Structural.Pair (plan byte)) (n : UInt64) := #[some (left shared r),some (right shared r),word n]

private theorem lhs (r : Structural.Pair (plan byte)) :
    Collection.value (encode r) (symbol byte "left") = r.value ∧ a r=num r.value :=
  key (encode r) r.live (name:="left") rfl
private theorem rhs (r : Structural.Pair (plan byte)) :
    Collection.value (encode r) (symbol byte "right") = r.other ∧ b r=num r.other :=
  key (encode r) r.valid (name:="right") rfl
private theorem a_eq (r : Structural.Pair (plan byte)) : a r=num r.value := (lhs r).2
private theorem b_eq (r : Structural.Pair (plan byte)) : b r=num r.other := (rhs r).2
private theorem both_eq (r : Structural.Pair (plan byte)) : both r=StructuralKeys.Owned.both r.value r.other := by
  unfold both left right
  rw [argument _ (lhs r).1,argument _ (rhs r).1]; rfl
private theorem fields_eq (r : Structural.Pair (plan byte)) (v : UInt64) : fields shared r v=pair shared r.value r.other v := by
  unfold fields left right
  rw [argument _ (lhs r).1,argument _ (rhs r).1]; cases shared <;> rfl

def packet (shared : Bool) (op : Relation) (r : Structural.Pair (plan byte)) : Adapter.Call :=
  let match_ := (plan byte).same r.value r.other
  let rank := Words.rank (num r.value) (num r.other)
  let ordered := pair shared r.value r.other rank
  let equal := if shared then pair true r.value r.other (StructuralKeys.bit match_) else StructuralKeys.Owned.both r.value r.other
  ⟨args shared op r,r.mem,r.policy,0,shared || op == .order || match_,if op == .order then ordered else equal,r.mem⟩
private theorem check (r : Structural.Pair (plan byte)) :
    (comparing byte shared op).spec (encode r) = packet shared op r := by
  have e : (a r == b r)=(plan byte).same r.value r.other := by rw [a_eq,b_eq,same]
  cases op
  · change Adapter.Call.mk (fields shared r r.state) r.mem r.policy 0 true
      (fields shared r (Words.rank (a r) (b r))) r.mem = _
    rw [fields_eq,fields_eq,a_eq,b_eq]
    cases shared <;> rfl
  cases shared
  all_goals
    have cmp : Question.test (encode r) (.cmp .eq (number byte "left") (number byte "right")) =
      (plan byte).same r.value r.other := e
    cases match_ : (plan byte).same r.value r.other <;>
      simp only [Contract.spec,Contract.answer,comparing,success,refuse,Adapter.Diagram.eval,cmp,match_,packet,Bool.false_eq_true,↓reduceIte]
  · change Adapter.Call.mk (both r) r.mem r.policy 0 false (both r) r.mem = _
    rw [both_eq]; rfl
  · change Adapter.Call.mk (both r) r.mem r.policy 0 true (both r) r.mem = _
    rw [both_eq]; rfl
  · change Adapter.Call.mk (fields true r r.state) r.mem r.policy 0 true (fields true r 0) r.mem = _
    rw [fields_eq,fields_eq]; rfl
  · change Adapter.Call.mk (fields true r r.state) r.mem r.policy 0 true (fields true r 1) r.mem = _
    rw [fields_eq,fields_eq]; rfl

private theorem answer (r : Structural.Pair (plan byte)) (ran : (packet shared op r).runs p q n) :
    (relates shared op (plan byte) r).run p q := by
  refine ⟨n,_,_,_,ran,?_⟩
  cases op
  · have h := Rank.integerKeys (num r.value) (num r.other) (order (byte:=byte) ..) (order (byte:=byte) ..)
    cases shared <;> exact ⟨_,rfl,rfl,rfl,h⟩
  cases shared
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨_,rfl,rfl,rfl,rfl⟩

def relate? (p : Checked) (q : CheckedProc) (byte shared : Bool) (op : Relation) :
    Option (Verified (relates shared op (plan byte)) p q) := do
  let c ← (comparing byte shared op).certify? p q
  return ⟨fun r => by
    have h := c.executes (encode r)
    rw [check] at h
    exact answer r h⟩
end Scalars
end Structural

end ViveProofs.Libraries.Authored
