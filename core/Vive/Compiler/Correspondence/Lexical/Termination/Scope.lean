-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Script

/-! The scope of a lexical block retains its binding order and all
    compiler-independent control values. Assignments update named
    locals. A nested declaration or pattern removes the positions
    it added when execution resumes in the surrounding scope. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
private def freeze (k : Binding) (x : Packet) := match k with | .named _ => [] | _ => x

def frame (s : Scope) : Scope := s.map fun (n,x) => (n,freeze n x)

@[simp] theorem frame_add : frame ((k,v)::s) = (k,freeze k v)::frame s := rfl

@[simp] theorem frame_named : frame (s.assign (.named n) v) = frame s := by
  induction s with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨k,_⟩ := x
    by_cases hit : Binding.named n = k
    · subst k; simp [Scope.assign,freeze]
    · simp [Scope.assign,hit,ih]

@[simp] theorem frame_cursor : frame (s.assign .cursor v) = (frame s).assign .cursor v := by
  induction s with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨k,_⟩ := x
    by_cases hit : Binding.cursor = k
    · subst k; simp [Scope.assign,freeze]
    · simp [Scope.assign,hit,ih]

@[simp] theorem frame_drop : frame (s.drop n) = (frame s).drop n := List.map_drop

@[simp] theorem frame_tail : frame s.tail = (frame s).tail := by cases s <;> rfl

theorem lookup_frame (s : Scope) : (frame s).lookup Binding.cursor = s.lookup Binding.cursor := by
  induction s with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨k,_⟩ := x
    by_cases hit : Binding.cursor = k
    · subst k; simp [List.lookup,freeze]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr hit,ih]

def Preserves (P : Scope → Prop) : Flow → Prop
  | .inl s | .inr (.again s) | .inr (.leave s) => P (frame s)
  | .inr (.answer _) => True

def Keeps (P : Scope → Prop) (a : Action) := ∀ {s log out}, P (frame s) → a s log out → Preserves P out

def Stable (a : Action) := ∀ P, Keeps P a

theorem Keeps.after (first : Keeps P a) (rest : Keeps P b) : Keeps P (Lexical.after a b) := by
  rintro s log out ok ⟨z,_,_,l,r,_⟩
  have hold := first ok l
  cases z
  · exact rest hold r
  · obtain ⟨_,rfl⟩ := r
    exact hold

theorem Keeps.select {test : Scalar} (yes : Keeps P r) (no : Keeps P s) : Keeps P (Lexical.select test r s) := by
  rintro x tr y hs ⟨z,_,_,l,k,_⟩
  rcases (Computation.run_handle ..).mp l with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v with
    | none => obtain ⟨_,rfl⟩ := k; exact True.intro
    | some b =>
      simp only [decideBranch] at k
      split at k <;> first | exact yes hs k | exact no hs k
  · obtain ⟨_,rfl⟩ := k; exact True.intro

theorem Keeps.effect : Keeps P (Computation.action (executeEffect e)) := by
  intro x tr y hs run
  rcases (Computation.run_handle ..).mp run with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v <;> first | exact hs | exact True.intro
  · exact True.intro

theorem Keeps.assign : Keeps P (Computation.action (enter false n d e)) := by
  intro x tr y hs run
  rcases (Computation.run_handle ..).mp run with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v
    · exact True.intro
    · simpa [save,Preserves] using hs
  · exact True.intro

theorem Keeps.declare (body : Stable r) : Keeps P (Lexical.after (Computation.action (enter true n d e)) (r.seq (.pure Flow.pop))) := by
  rintro x tr y hs ⟨z,_,_,l,k,_⟩
  rcases (Computation.run_handle ..).mp l with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v with
    | none => obtain ⟨_,rfl⟩ := k; exact True.intro
    | some v =>
      obtain ⟨z,_,_,used,⟨_,rfl⟩,_⟩ := k
      have ok := body (fun s => P s.tail) (s := (.named n,v)::x) hs used
      rcases z with _|(_|_|_) <;> simpa only [Flow.pop,Preserves,frame_tail] using ok
  · obtain ⟨_,rfl⟩ := k; exact True.intro

theorem Keeps.inspect {arms : Arms} {r : Fin arms.size → Action} (bodies : ∀ i, Stable (r i)) : Keeps P (arms.run e r) := by
  rintro x tr y hs ⟨z,_,_,l,k,_⟩
  rcases (Computation.run_handle ..).mp l with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v with
    | none => obtain ⟨_,rfl⟩ := k; exact True.intro
    | some ws =>
      simp only [Arms.route] at k
      split at k
      · obtain ⟨_,rfl⟩ := k; exact True.intro
      · rename_i i hit
        obtain ⟨z,_,_,used,⟨_,rfl⟩,_⟩ := k
        have keep : P ((frame (arms[i].scope ws x)).drop arms[i].names.length) := by rw [←frame_drop,Arm.closes]; exact hs
        have ok := bodies i (fun s => P (s.drop arms[i].names.length)) keep used
        rcases z with _|(_|_|_) <;> simpa only [Flow.remove,Preserves,frame_drop] using ok
  · obtain ⟨_,rfl⟩ := k; exact True.intro

end Termination

end Vive.Compiler.Correspondence.Lexical
