-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Checkpoints

/-! Follow the rest of a concrete execution from one distinguished
    instruction. At a designated source position we can split this
    execution into actual prefixes before and after that position. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

inductive Continuation (g : Checked) (q : CheckedProc) (policy : RunPolicy)
    (pc : Nat) (s : Slots) (log : List Event) : Nat → Slots → List Event → Prop
  | here : Continuation g q policy pc s log pc s log
  | next (prefix_ : Continuation g q policy pc s log i t events) (step : Physical g q policy i t events j r last) :
      Continuation g q policy pc s log j r last

theorem Continuation.actual (ran : Continuation g q policy pc s log j r events) (base : Actual g q policy init pc s log) :
    Actual g q policy init j r events := by
  induction ran with
  | here => exact base
  | next _ step ih => exact ih.tick step

theorem Actual.fromStart (ran : Actual g q policy init j r events) :
    Continuation g q policy 0 init [] j r events := by
  induction ran with
  | start => exact .here
  | jump _ hit ih => exact ih.next (.jump hit)
  | act _ hit run ih => exact ih.next (.act hit run)
  | localTransfer _ no => contradiction

variable {s : Program} {q : CheckedProc} {policy : RunPolicy} {P : Nat → Slots → Prop}

def Preserves (s : Program) (q : CheckedProc) (policy : RunPolicy) (stop : Nat) (P : Nat → Slots → Prop) :=
  ∀ {i a l j b r}, i ≠ stop → a.size = q.decl.slots.length → P i a → SourceTick s q policy i a l j b r → P j b

def Crosses (s : Program) (q : CheckedProc) (policy : RunPolicy) (stop : Nat) (P : Slots → Prop)
    (pc : Nat) (x : Slots) (log : List Event) (last : Nat) (y : Slots) (events : List Event) :=
  ∃ mid b sample, Reached s q stop mid ∧ P b ∧
    Continuation s.graph q policy pc x log mid b sample ∧ Continuation s.graph q policy mid b sample last y events

/-- A continuation preserves the invariant until it reaches the named
    source position. From there it carries evidence of the earlier
    visit, even after publication, another call or a loop backedge. -/
theorem Valid.crosses (alignment : Valid s q) (initial : init.size = q.decl.slots.length)
    (actual : Actual s.graph q policy init pc a log) (at_ : Reached s q first pc)
    (start : P first a) (safe : Preserves s q policy stop P)
    (ran : Continuation s.graph q policy pc a log last y events) :
    (∃ j, Reached s q j last ∧ P j y ∧ j ≠ stop) ∨ Crosses s q policy stop (P stop) pc a log last y events := by
  induction ran with
  | here =>
    by_cases done : first = stop
    · subst first; exact .inr ⟨_,_,_,at_,start,.here,.here⟩
    · exact .inl ⟨_,at_,start,done⟩
  | next past step ih =>
    rcases ih with ⟨j,at_,holds,more⟩|⟨mid,b,sample,at_,done,before,after⟩
    · have h := past.actual actual
      obtain ⟨k,atNext,advance⟩ := alignment.advance initial h at_ step
      have hp := safe more (h.size.trans initial) holds advance
      by_cases e : k = stop
      · subst k; exact .inr ⟨_,_,_,atNext,hp,past.next step,.here⟩
      · exact .inl ⟨_,atNext,hp,e⟩
    · exact .inr ⟨mid,b,sample,at_,done,before,after.next step⟩

def Advances (s : Program) (i last : Nat) : Option Instr → Prop
  | some (.jump next) => i < next ∧ next ≤ last
  | some (.step op y n) => i < y ∧ y ≤ last ∧ (Alignment.refusal s.graph s.graph op = true → i < n ∧ n ≤ last)
  | _ => False

instance : Decidable (Advances s i last ins) := by
  cases ins with
  | none => unfold Advances; infer_instance
  | some op => cases op <;> unfold Advances <;> infer_instance

/-- All source actions on the way to publication advance within
    the indicated interval. Physical frame transfers may interleave. -/
abbrev Passage (s : Program) (first last : Nat) :=
  first ≤ last ∧ ∀ i ∈ List.range' first (last-first), Advances s i last (s.read i)

theorem Passage.at_ (path : Passage s first last) (lo : first ≤ i) (hi : i < last) : Advances s i last (s.read i) :=
  path.2 i (List.mem_range'.mpr ⟨i-first, by omega, by omega⟩)

theorem Passage.returned (path : Passage s first last) (lo : first ≤ i) (hi : i ≤ last)
    (align : Valid s q) (at_ : Reached s q i pc) (returned : q.code[pc]? = some (.ret ok)) : i = last := by
  by_cases h : i = last
  · exact h
  have progress := path.at_ lo (by omega)
  obtain ⟨_,rel,_⟩ := align _ _ at_
  cases rel with
  | halt t _ => simp [Advances,t] at progress
  | action _ hit _ _ | jump _ hit | insertedJump hit | fault _ hit | rearrange hit _ => simp [hit] at returned

def Carried (s : Program) (q : CheckedProc) (policy : RunPolicy) (first last : Nat)
    (value : Nat → Slots → α) :=
  ∀ {i a j b}, first ≤ i → i < last → a.size = q.decl.slots.length →
    Edge s.graph q.decl s.read (emitted s q) policy i a j b → value j b = value i a

theorem Passage.tick (path : Passage s first last) (lo : first ≤ i) (hi : i < last)
    (step : SourceTick s q policy i a log j b log') (size : a.size = q.decl.slots.length) :
    first ≤ j ∧ j ≤ last ∧ ∀ {α : Type} (point : Nat → Slots → α), Carried s q policy first last point → point j b = point i a := by
  have moves := path.at_ lo hi
  have advance : ∀ j b, first ≤ j → j ≤ last → Edge s.graph q.decl s.read (emitted s q) policy i a j b →
      first ≤ j ∧ j ≤ last ∧ ∀ {α : Type} (point : Nat → Slots → α), Carried s q policy first last point → point j b = point i a := by
    intro j b went before edge
    exact ⟨went,before,fun _ h => h lo hi size edge⟩
  cases step with
  | stay => exact ⟨lo,by omega,fun _ _ => rfl⟩
  | jump hit =>
    simp only [hit,Advances] at moves
    exact advance _ _ (by omega) moves.2 (.jump hit)
  | @act _ _ _ _ _ ok _ _ hit ran =>
    simp only [hit,Advances] at moves
    have next := Edge.act hit ran (g := s.graph) (extra := emitted s q) (d := q.decl) (policy := policy)
    cases ok with
    | false =>
      have edge := moves.2.2 (ran.enabled rfl)
      exact advance _ _ (Nat.le_trans lo (Nat.le_of_lt edge.1)) edge.2 next
    | true => exact advance _ _ (Nat.le_trans lo (Nat.le_of_lt moves.1)) moves.2.1 next
  | localTransfer permitted ran => exact advance _ _ lo (by omega) (.insert permitted ran)

def Arrived (s : Program) (q : CheckedProc) (policy : RunPolicy) (first last : Nat) (initial : Slots) (i : Nat) (t : Slots) :=
  first ≤ i ∧ i ≤ last ∧ ∀ {α : Type} (point : Nat → Slots → α),
    Carried s q policy first last point → point i t = point first initial

theorem Passage.crossed (path : Passage s first last) (align : Valid s q) (size : init.size = q.decl.slots.length)
    (initial : Actual s.graph q policy init pc a log) (at_ : Reached s q first pc)
    (tail_ : Continuation s.graph q policy pc a log end_ y events) (ret : q.code[end_]? = some (.ret ok)) :
    Crosses s q policy last (Arrived s q policy first last a last) pc a log end_ y events := by
  have safe : Preserves s q policy last (Arrived s q policy first last a) := by
    intro i x _ j t _ neq width old step
    obtain ⟨lo,hi,seen⟩ := old
    obtain ⟨passed,until_,h⟩ := path.tick lo (by omega) step width
    exact ⟨passed,until_,fun _ ok => (h _ ok).trans (seen _ ok)⟩
  rcases align.crosses size initial at_ ⟨Nat.le_refl _,path.1,fun _ _ => rfl⟩ safe tail_ with ⟨i,pending,a,diff⟩ | ok
  · exact False.elim (diff (path.returned a.1 a.2.1 align pending ret))
  · exact ok

end Vive.Compiler.Correspondence.Frame.Order
