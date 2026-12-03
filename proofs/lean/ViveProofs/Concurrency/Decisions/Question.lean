-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

/-! A run policy is observed through dispatch admission and allocator
    requests. Recording each response permits symbolic execution
    under all policies consistent with the responses so far. -/
namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference

inductive Question where
  | fixed
  | admit
  | request (capacity attempt : Nat)
  deriving DecidableEq

def Question.answer (p : RunPolicy) : Question → Bool
  | .fixed => true
  | .admit => p.admitParallel
  | .request total attempt => total ≤ p.maxElements && p.denyAttempt != some attempt

private def choose (b : Bool) : Question → RunPolicy
  | .fixed => {}
  | .admit => {admitParallel := b}
  | .request size i => {maxElements := size, denyAttempt := if b then none else some i}

private theorem chosen (q : Question) (needed : q ≠ .fixed) (b : Bool) : q.answer (choose b q) = b := by
  cases q <;> cases b <;> simp_all [Question.answer,choose]

def demand (m : Memory) (n : Nat) := if n == 0 then Question.fixed else .request (m.held+n) m.attempts

theorem agrees (same : (demand m n).answer p = (demand m n).answer q) :
    Reference.request p m n = Reference.request q m n := by
  unfold demand at same
  unfold Reference.request
  by_cases zero : n == 0
  · simp [zero]
  · simp only [zero,Bool.false_eq_true,if_false,Question.answer] at same
    simp only [zero,Bool.false_eq_true,if_false,same]

abbrev History := List (Question × Bool)
def Covers (h : History) (p : RunPolicy) := ∀ k v, (k,v) ∈ h → k.answer p = v

abbrev Valid (h : History) (P : RunPolicy → Prop) := ∀ p, Covers h p → P p

theorem start (p : RunPolicy) : Covers [] p := by intro _ _; simp

private theorem Covers.cons (h : Covers hs p) (b : k.answer p = v) : Covers ((k,v)::hs) p := by
  intro u w pair
  rcases List.mem_cons.mp pair with e | hit
  · cases e; exact b
  · exact h u w hit


/-- A decision tree can be read without executing the machine again. -/
inductive Diagram (α : Type) where
  | value (v : α)
  | ask (question : Question) (yes no : Diagram α)
  deriving DecidableEq

def Diagram.read (p : RunPolicy) : Diagram α → α
  | .value v => v
  | .ask k yes no => if k.answer p then yes.read p else no.read p

abbrev Tree (h : History) (P : RunPolicy → α → Prop) := {d : Diagram α // Valid h (fun p => P p (d.read p))}

/-- Check the continuation once per possible answer to this question.
    A repeated question follows the answer from the current path. -/
def split {P : RunPolicy → α → Prop} (h : History) (k : Question)
    (cont : (q : RunPolicy) → (hs : History) → Valid hs (fun p => k.answer p = k.answer q) → Result (Tree hs P)) :
    Result (Tree h P) :=
  if static : k = .fixed then cont {} h (by cases static; exact fun _ _ => rfl)
  else do
    let next := fun (v : Bool) (hs : History) (hv : (k,v) ∈ hs) =>
      cont (choose v k) hs (fun _ valid => (valid _ _ hv).trans (chosen k static v).symm)
    if known : (k,true) ∈ h then return ← next true h known
    if known : (k,false) ∈ h then return ← next false h known
    let yes ← next true ((k,true)::h) List.mem_cons_self
    let no ← next false ((k,false)::h) List.mem_cons_self
    return ⟨.ask k yes.val no.val,by
      intro p valid
      dsimp only [Diagram.read]
      cases ans : k.answer p
      · exact no.property p (valid.cons ans)
      · exact yes.property p (valid.cons ans)⟩

def branch {P : RunPolicy → Prop} (h : History) (k : Question)
    (cont : (q : RunPolicy) → (hs : History) → Valid hs (fun p => k.answer p = k.answer q) → Result (PLift (Valid hs P))) :
    Result (PLift (Valid h P)) := do
  let d ← split (P := fun p (_ : Unit) => P p) h k (fun q hs same => do
    let ok ← cont q hs same
    return ⟨.value (),ok.down⟩)
  return ⟨d.property⟩

end ViveProofs.Concurrency.Decisions
