-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Continuations
import Vive.Compiler.Correspondence.Lifetimes

/-! A value can have a different physical location at each point
    between the return of a call and publication of its results.
    Track all of those locations forward from that particular reply. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

abbrev Places (width : Nat) (op : Op) (src dst : Nat) :=
  (src = dst ∧ Lifetime.stable op (.reg src) = true) ∨ (dst < width ∧ Lifetime.Copy op (.reg src) (.reg dst))

theorem Places.value (ok : Places width op src dst) (effect : Performs g d policy s op e status t)
    (bound : s.size = width) : liveAt t dst = liveAt s src := by
  rcases ok with ⟨rfl,keep⟩ | ⟨inside,copy⟩
  · exact Lifetime.unchanged effect keep
  · exact Lifetime.copied effect copy (by simpa [Lifetime.bounded,bound] using inside)

/-- Before a result is dropped its obligation is a future vacancy.
    After the drop the current slot must carry that vacancy. -/
inductive Place where
  | current (slot : Nat)
  | vacancy (slot : Nat)
  deriving DecidableEq

def Place.value (s : Slots) : Place → Result Reference.Value
  | .current i => liveAt s i
  | .vacancy i => liveAt #[] i

def Place.stable (op : Op) : Place → Bool
  | .current i => Lifetime.stable op (.reg i)
  | .vacancy _ => true

def PlacesAt (width : Nat) (op : Op) : Place → Place → Prop
  | .current i, .current j => Places width op i j
  | .vacancy i, .current j => i = j ∧ j < width ∧ (op = .drop j ∨ op = .clear j)
  | .vacancy i, .vacancy j => i = j
  | _, _ => False

instance : Decidable (PlacesAt width op a b) := by cases a <;> cases b <;> unfold PlacesAt <;> infer_instance

private theorem PlacesAt.value (moves : PlacesAt width op a b) (effect : Performs g d policy s op e status t)
    (size : s.size = width) : Place.value t b = Place.value s a := by
  cases a <;> cases b
  · exact Places.value moves effect size
  · contradiction
  · rename_i i j
    obtain ⟨rfl,inside,action⟩ := moves
    have in_ : i < s.size := size ▸ inside
    rcases action with rfl|rfl
    · cases effect with
      | scheduled run => cases run
      | denied permits => cases permits
      | primitive h =>
        obtain ⟨_,_,eq⟩ := Result.bind_ok h
        cases eq
        simp [Place.value,liveAt,in_]
    · cases effect with
      | scheduled run => cases run
      | denied permits => cases permits
      | primitive h =>
        cases h
        simp [Place.value,liveAt,in_]
  · cases moves
    rfl

private theorem Place.same (h : Place.stable op place = true) (effect : Performs g d policy s op e status t) :
    Place.value t place = Place.value s place := by
  cases place with
  | current i => exact Lifetime.unchanged (key := .reg i) effect h
  | vacancy i => rfl

def Sends (width : Nat) (g : Checked) (loc : Nat → Place) (i : Nat) : Option Instr → Prop
  | some (.jump j) => loc i = loc j
  | some (.step op y n) => PlacesAt width op (loc i) (loc y) ∧
      (Alignment.refusal g g op = true → PlacesAt width op (loc i) (loc n))
  | _ => False

instance : Decidable (Sends width g loc i ins) := by
  cases ins with
  | none => unfold Sends; infer_instance
  | some op => cases op <;> unfold Sends <;> infer_instance

def Keeps (p : Program) (slot : Place) : Instr → Prop
  | .step op .. => transfer p.script op = true → Place.stable op slot = true
  | _ => True

instance : Decidable (Keeps p slot ins) := by cases ins <;> unfold Keeps <;> infer_instance

abbrev Holds (p : Program) (q : CheckedProc) (first last : Nat) (loc : Nat → Place) :=
  ∀ i ∈ List.range' first (last-first),
    Sends q.decl.slots.length p.graph loc i (p.read i) ∧
      ((∀ ins ∈ q.code.toList, Keeps p (loc i) ins) ∨
        ∃ u ∈ p.script.loans, during u i ∧ loc i = .current u.saved)

theorem Holds.carried (h : Holds p q first last loc) :
    Carried p q policy first last (fun i slots => Place.value slots (loc i)) := by
  intro i a j b lo hi width edge
  obtain ⟨sent,extra⟩ := h i (List.mem_range'.mpr ⟨i-first,by omega,by omega⟩)
  cases edge with
  | jump hit =>
    simp only [hit,Sends] at sent
    exact congrArg (Place.value a) sent.symm
  | @act _ _ _ _ _ ok _ hit ran =>
    simp only [hit,Sends] at sent
    cases ok with
    | false => exact (sent.2 (ran.enabled rfl)).value ran width
    | true => exact sent.1.value ran width
  | insert permitted ran =>
    obtain ⟨pass,_,_,hit⟩ := emitted_iff.mp permitted
    obtain ⟨local_,stable⟩ := Bool.and_eq_true_iff.mp pass
    rcases extra with all|⟨u,mem,at_,slot⟩
    · exact Place.same (all _ hit local_) ran
    · apply Place.same _ ran
      rw [slot]
      exact of_decide_eq_true stable u (List.mem_append_left _ mem) at_

end Vive.Compiler.Correspondence.Frame.Order
