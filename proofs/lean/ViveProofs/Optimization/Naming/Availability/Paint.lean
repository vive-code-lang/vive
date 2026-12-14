-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Needs
import ViveProofs.Optimization.Naming.Availability.Frames
import ViveProofs.Optimization.Naming.Roles
import Vive.Core.Typing.Delta.Plain
import ViveProofs.Typing.Producer.Allocated

/-! The frame transition realizes each gain or loss in the instruction’s operand roles. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
open ViveProofs.Typing.Producer.Allocated (slots restore)

theorem mapped (r : ReadMap) (change_ : Changes k) :
    (k,i) ∈ (operands (r.operation op)).1 ↔ (k,i) ∈ (operands op).1 := by
  have id_ (j) : r.operand k j = j := by cases k <;> first | contradiction | rfl
  rw [slots,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,member,eq⟩
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    simpa only [←e,id_] using member
  intro hit
  exact ⟨(k,i),hit,by rw [id_]⟩

theorem regular (p : Primitive op) (r : ReadMap) (no : restoresLoan op = false) : edits (r.operation op) := by
  cases op <;> first | contradiction | rfl | skip
  case bank b | object b | protocol b | destination b | host b => cases b <;> first | contradiction | rfl

theorem restored (r : ReadMap) (yes : restoresLoan op) : result g f (r.operation op) ok = f := by
  rw [←restore op r] at yes
  exact Plain.restored yes

theorem old (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out)
    (restores : restoresLoan op) (pos : Gains op i) : mark f i := by
  unfold restoresLoan at restores
  split at restores <;> try contradiction
  case h_1 j v _ _ edit =>
    simp only [Check.transfer] at ok
    split at ok <;> try contradiction
    simp only [pure_bind] at ok
    obtain ⟨_,test,_⟩ := Result.bind_ok ok
    have input : mark f j := (present _).mpr (Check.Flow.AccessFacts.required test)
    cases edit <;> simp [Gains,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run] at pos
    rw [pos]
    exact input

private theorem loss (h : Loses op i) : restoresLoan op = false := by
  unfold restoresLoan
  split <;> try rfl
  all_goals
    simp [Loses,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run] at h
    split at h <;> simp at h

theorem paint {ps : List (Nat × SlotState)} (hi : i < f.size)
    (all : ∀ v, (i,v) ∈ ps → occupied v = b) (start : mark f i = b ∨ ∃ v, (i,v) ∈ ps) :
    mark (applyChanges f ps) i = b := by
  induction ps generalizing f with
  | nil =>
    cases start with
    | inl h => exact h
    | inr h => simp at h
  | cons p ps ih =>
    obtain ⟨j,v⟩ := p
    change mark (applyChanges (f.setIfInBounds j v) ps) i = _
    refine ih (by simpa) (fun v m => all v (.tail _ m)) ?_
    by_cases eq : j = i
    · subst j
      exact .inl (by simp [mark,getElem!_def,hi,all v List.mem_cons_self])
    rcases start with start | ⟨v,h⟩
    · left
      simpa [mark,getElem!_def,Array.getElem?_setIfInBounds_ne eq] using start
    exact .inr ⟨v,(List.mem_cons.mp h).resolve_left (fun p => eq (Prod.mk.inj p).1.symm)⟩

private theorem changes_mem (r : ReadMap) (reg : edits (r.operation op)) :
    (i,v) ∈ updates g f (r.operation op) true ↔
      ((.write,i) ∈ (operands op).1 ∧ v = writeState g (r.operation op) i) ∨
      ((.take,i) ∈ (operands op).1 ∧ v = takeState g f (r.operation op)) ∨
      ((.clear,i) ∈ (operands op).1 ∧ v = .vacant) := by
  rw [updates_roles reg,if_pos rfl,changes_roles,List.mem_filterMap]
  constructor
  · rintro ⟨⟨role,j⟩,mem,eq⟩
    cases role <;> cases eq
    all_goals first
      | exact .inl ⟨(mapped r (by trivial)).mp mem,rfl⟩
      | exact .inr (.inl ⟨(mapped r (by trivial)).mp mem,rfl⟩)
      | exact .inr (.inr ⟨(mapped r (by trivial)).mp mem,rfl⟩)
  rintro (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩) <;> exact ⟨_,(mapped r (by trivial)).mpr h,rfl⟩

theorem kept (prim : Primitive op) (r : ReadMap) (inside : i < f.size)
    (live : mark f i) (safe : ¬Loses op i) : mark (result g f (r.operation op) true) i := by
  cases yes : restoresLoan op
  case true => rw [restored r yes]; exact live
  refine paint inside ?_ (.inl live)
  intro v mem
  rcases (changes_mem r (regular prim r yes)).mp mem with ⟨_,rfl⟩ | ⟨take,_⟩ | ⟨clear,_⟩
  · exact writeState_occupied _ _ _
  · exact (safe (.inl take)).elim
  · exact (safe (.inr clear)).elim

theorem gained (prim : Primitive op) (ty : HasOperands g op) (width : f.size = g.slots.size)
    (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) (r : ReadMap) (h : Gains op i) :
    mark (result g f (r.operation op) true) i = true := by
  cases yes : restoresLoan op
  case true => rw [restored r yes]; exact old ok yes h
  have item := regular prim r yes
  have inside : i < f.size := by rw [width]; exact h.elim (fun k => ty.2.1 _ k) (fun k => ty.2.1 _ k)
  apply paint inside
  · intro v mem
    rcases (changes_mem r item).mp mem with ⟨_,rfl⟩ | ⟨take,_⟩ | ⟨clear,_⟩
    · exact writeState_occupied _ _ _
    · exact (disjoint prim ty.1 i h (.inl take)).elim
    exact (disjoint prim ty.1 i h (.inr clear)).elim
  rcases h with write | edit
  · exact .inr ⟨_,(changes_mem r item).mpr (.inl ⟨write,rfl⟩)⟩
  exact .inl ((present _).mpr ((checked ok).1 _ edit trivial))

theorem lost (prim : Primitive op) (ty : HasOperands g op) (width : f.size = g.slots.size)
    (r : ReadMap) (h : Loses op i) : mark (result g f (r.operation op) true) i = false := by
  have item := regular prim r (loss h)
  have inside : i < f.size := by rw [width]; exact h.elim (fun k => ty.2.1 _ k) (fun k => ty.2.1 _ k)
  apply paint inside
  · intro v mem
    rcases (changes_mem r item).mp mem with ⟨write,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact (disjoint prim ty.1 i (.inl write) h).elim
    · exact takeState_empty _ _ _
    rfl
  rcases h with take | clear
  · exact .inr ⟨_,(changes_mem r item).mpr (.inr (.inl ⟨take,rfl⟩))⟩
  exact .inr ⟨_,(changes_mem r item).mpr (.inr (.inr ⟨clear,rfl⟩))⟩

end ViveProofs.Optimization.Naming.Availability
