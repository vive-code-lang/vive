-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceLoans.Regions
import Vive.Core.Check.Flow.Payload
import Vive.Core.Result.Lists
import Vive.Core.Typing.Frame

/-! A successful projected access test excludes structural overlap
    with every operand and every live loan at the inspected site. -/
namespace Vive.Core.Check.Flow
open Typing (operands)

theorem slots_of_placeOperands (op : Op) : placeOperands op = (operands op).1 := by
  apply Operation.foldOperands_rel op (fun (xs : List (IR.Role × Nat)) (ys : List (IR.Role × Nat) × List Nat) => xs = ys.1)
  · rfl
  · intro role i x y eq
    simp only [eq]
  intro w x y eq
  cases w <;> exact eq

private theorem candidate (ok : checkPlaceLoan scope pc ps s loans i = .ok ()) (test : loans.overlaps ps i) :
    ∀ v ∈ s.toList, ∀ j ∈ v.parents, ps.overlaps i j = false := by
  simp only [checkPlaceLoan,test,if_true] at ok
  cases h : s.findIdx? (fun v => v.parents.any (ps.overlaps i))
  case some => rw [h] at ok; contradiction
  have clear := Array.findIdx?_eq_none_iff.mp h
  intro v m j h
  apply Bool.eq_false_iff.mpr
  intro yes
  have hit := List.any_eq_true.mpr ⟨j,h,yes⟩
  rw [clear v (by simpa using m)] at hit
  contradiction

private theorem onlySlot {ps : Places} {labels : Std.HashMap Nat Nat}
    (left : labels[ps.label i]? = some i) (right : labels[ps.label j]? = some j)
    (absent : (ps.path j).tail.any labels.contains = false) (related : ps.label i ∈ ps.path j) : i = j := by
  have unique : ps.label i = ps.label j := by
    change ps.label i = (ps.path j).head!
    cases path : ps.path j <;> rw [path] at related absent
    · contradiction
    obtain here | prev := List.mem_cons.mp related
    · exact here
    have included : labels.contains (ps.label i) := by simp [Std.HashMap.contains_eq_isSome_getElem?,left]
    exact (List.any_eq_false.mp absent _ prev included).elim
  rw [unique,right] at left
  exact Option.some.inj left.symm

/-- Filtering peers preserves the exact first conflicting place and error. -/
theorem checkPlaceOperands_peers {touched : List (IR.Role × Nat)} (hit : a ∈ touched) :
    checkPlaceOperands scope ps (ps.peers touched) a.2 = checkPlaceOperands scope ps touched a.2 := by
  unfold Places.peers
  dsimp only
  split
  · rfl
  split
  · rename_i good
    have clear : touched.find? (fun (_,j) => ps.overlaps a.2 j) = none := by
      apply List.find?_eq_none.mpr
      intro b mem clash
      simp only [List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at good
      obtain ⟨ia,noA⟩ := good a hit
      obtain ⟨ib,noB⟩ := good b mem
      obtain ⟨ne,lr|rl⟩ := Places.related clash
      · exact ne (onlySlot ia ib noB lr)
      · exact ne (onlySlot ib ia noA rl).symm
    unfold checkPlaceOperands
    rw [clear]; rfl
  · rfl

private theorem peers (ok : checkPlaceOperands scope ps touched i = .ok ()) : ∀ v ∈ touched, ps.overlaps i v.2 = false := by
  unfold checkPlaceOperands at ok
  split at ok <;> try contradiction
  rename_i h
  intro v mem
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h _ mem)

private theorem clear (ok : checkPlaceLoan scope pc ps s loans i = .ok ()) (index : loans.Indexed (some ps) slots s) :
    ∀ v ∈ s.toList, ∀ j ∈ v.parents, ps.overlaps i j = false := by
  intro v member j m
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp (show v ∈ s by simpa using member)
  have held : j ∈ s[k]!.parents := by rw [getElem!_pos s k hk,eq]; exact m
  have test := index.overlap held hk yes
  rw [candidate ok test v member j m] at yes
  contradiction

def Isolated (ps : Places) (enabled : Bool) (s : Live) (op : Op) :=
  ∀ a ∈ (operands op).1, (a.1 matches .read | .address) = false →
    (∀ b ∈ (operands op).1, ps.overlaps a.2 b.2 = false) ∧
    (enabled → ∀ v ∈ s.toList, ∀ j ∈ v.parents, ps.overlaps a.2 j = false)

theorem isolated {enabled : Bool} (ok : checkPlaceAccess scope pc ps s loans op = .ok ())
    (index : enabled = true → loans.Indexed (some ps) slots s) : inPlace scope.slot op ∨ Isolated ps enabled s op := by
  by_cases part : inPlace scope.slot op
  · exact .inl part
  right
  simp only [checkPlaceAccess,part,if_false,pure_bind,slots_of_placeOperands] at ok
  obtain ⟨_,loop,_⟩ := Result.bind_ok ok
  let touched := (operands op).1
  have checked : ∀ a ∈ touched, (a.1 matches .read | .address) = false →
      checkPlaceOperands scope ps (ps.peers touched) a.2 = .ok () ∧
      checkPlaceLoan scope pc ps s loans a.2 = .ok () := by
    refine Result.each loop ?_
    rintro ⟨role,i⟩ prev ack ran
    dsimp only at ran ⊢
    cases role <;> simp only [changed,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at ran ⊢
    all_goals try solve | cases ran; exact ⟨⟨_,rfl⟩,fun no => by contradiction⟩
    all_goals
      obtain ⟨_,v,ran⟩ := Result.bind_ok ran
      obtain ⟨_,u,ran⟩ := Result.bind_ok ran
      cases ran
      exact ⟨⟨_,rfl⟩,fun _ => ⟨u,v⟩⟩
  intro a hit write
  obtain ⟨u,v⟩ := checked a hit write
  rw [checkPlaceOperands_peers hit] at u
  exact ⟨peers u,fun on => clear v (index on)⟩

def Disjoint (c : Config) (s : Live) (op : Op) :=
  ∀ ps, c.places = some ps → inPlace c.scope.slot op ∨ Isolated ps c.loanStates s op

theorem disjoint (pass : access c pc s loans op = .ok ()) (ok : c.loanStates → loans.Indexed c.places c.slots s) :
    Disjoint c s op := by
  intro ps here
  unfold access at pass
  obtain ⟨_,_,pass⟩ := Result.bind_ok pass
  simp only [here] at pass ok
  obtain ⟨_,hit,_⟩ := Result.bind_ok pass
  exact isolated (located hit) ok

end Vive.Core.Check.Flow
