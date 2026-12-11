-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Policy.Question

/-! A run policy is observed through dispatch admission and allocator
    requests. Recording each response permits symbolic execution
    under all policies consistent with the responses so far. -/
namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference

export Vive.Core.Reference.Policy (Question demand agrees)

namespace Question
export Vive.Core.Reference.Policy.Question (answer fixed admit request)
end Question

abbrev History := List (Question × Bool)
def Covers (h : History) (p : RunPolicy) := ∀ k v, (k,v) ∈ h → k.answer p = v

instance : Decidable (Covers h p) :=
  decidable_of_iff (h.all (fun (k,b) => k.answer p == b)) (by simp [Covers])

abbrev Valid (h : History) (P : RunPolicy → Prop) := ∀ p, Covers h p → P p

theorem start (p : RunPolicy) : Covers [] p := by intro _ _; simp

private theorem Covers.cons (h : Covers hs p) (b : k.answer p = v) : Covers ((k,v)::hs) p := by
  intro u w pair
  rcases List.mem_cons.mp pair with e | hit
  · cases e; exact b
  · exact h u w hit

private def accepted : Question × Bool → Nat
  | (.request n _,true) => n
  | _ => 0

private def peak (h : History) := h.foldr (fun x n => max (accepted x) n) 0

private theorem peak_le : peak h ≤ n ↔ ∀ x ∈ h, accepted x ≤ n := by
  induction h with
  | nil => simp [peak]
  | cons x xs ih =>
    change max (accepted x) (peak xs) ≤ n ↔ _
    simp only [Nat.max_le,List.forall_mem_cons,ih]

private def requiredDenial (m : Nat) : Question × Bool → Option Nat
  | (.request n i,false) => if n ≤ m then some i else none
  | _ => none

/-- Use the least capacity that admits every successful request. A
    refusal at or below that capacity must use the one denied attempt. -/
def History.representative (h : History) : RunPolicy :=
  let n := peak h
  {maxElements := n,denyAttempt := h.findSome? (requiredDenial n),admitParallel := decide ((.admit,false) ∉ h)}

private theorem Covers.capacity (ok : Covers h p) : peak h ≤ p.maxElements := by
  apply peak_le.mpr
  rintro ⟨k,b⟩ mem
  have seen := ok k b mem
  cases k <;> cases b <;> try exact Nat.zero_le _
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp seen).1

private theorem Covers.refused (ok : Covers h p) (no : (.request n i,false) ∈ h)
    (enough : n ≤ peak h) : p.denyAttempt = some i := by
  have refusal := ok _ _ no
  simpa [Question.answer,Nat.le_trans enough ok.capacity] using refusal

private theorem Covers.denial (ok : Covers h p) (found : h.findSome? (requiredDenial (peak h)) = some i) :
    p.denyAttempt = some i := by
  obtain ⟨⟨k,b⟩,mem,eq⟩ := List.exists_of_findSome?_eq_some found
  cases k <;> cases b <;> try contradiction
  simp only [requiredDenial] at eq
  split at eq <;> try contradiction
  cases Option.some.inj eq
  exact ok.refused mem (by assumption)

/-- Every realizable history is covered by its representative. -/
theorem Covers.representative (ok : Covers h p) : Covers h (History.representative h) := by
  intro k b mem
  have known := ok k b mem
  cases k with
  | fixed => exact known
  | admit =>
    cases b
    · simp [Question.answer,History.representative,mem]
    · have absent : (.admit,false) ∉ h := fun seen => Bool.false_ne_true ((ok _ _ seen).symm.trans known)
      simp [Question.answer,History.representative,absent]
  | request n i =>
    cases b
    · by_cases fits : n ≤ peak h
      · have failed := ok.refused mem fits
        cases found : h.findSome? (requiredDenial (peak h)) with
        | none =>
          have impossible := List.findSome?_eq_none_iff.mp found _ mem
          simp [requiredDenial,fits] at impossible
        | some j =>
          have same := Option.some.inj ((ok.denial found).symm.trans failed)
          simp [Question.answer,History.representative,found,same]
      · simp [Question.answer,History.representative,fits]
    · have fits : n ≤ peak h := peak_le.mp (Nat.le_refl _) _ mem
      have absent : h.findSome? (requiredDenial (peak h)) ≠ some i := fun seen => by
        simp [Question.answer,ok.denial seen] at known
      simp [Question.answer,History.representative,absent,fits]

/-- A decision tree can be read without executing the machine again. -/
inductive Diagram (α : Type) where
  | value (v : α)
  | ask (question : Question) (yes no : Diagram α)
  deriving DecidableEq

def Diagram.read (p : RunPolicy) : Diagram α → α
  | .value v => v
  | .ask k yes no => if k.answer p then yes.read p else no.read p

abbrev Tree (h : History) (P : RunPolicy → α → Prop) := {d : Diagram α // Valid h (fun p => P p (d.read p))}

/-- Ask only when both answers occur under policies consistent with
    this path. One representative already supplies the first answer. -/
def split {P : RunPolicy → α → Prop} (h : History) (k : Question)
    (cont : (q : RunPolicy) → (hs : History) → Valid hs (fun p => k.answer p = k.answer q) → Result (Tree hs P)) :
    Result (Tree h P) :=
  if fixed : k = .fixed then cont {} h (by cases fixed; exact fun _ _ => rfl)
  else
    let p := History.representative h
    let b := k.answer p
    if known : (k,b) ∈ h then cont p h (fun _ ok => ok _ _ known)
    else
      let other := History.representative ((k,!b)::h)
      if possible : Covers ((k,!b)::h) other then do
        let choose (v : Bool) := if v = b then p else other
        have answers (v : Bool) : k.answer (choose v) = v := by
          unfold choose
          split
          · rename_i eq; exact eq.symm
          · rename_i differs
            exact (possible _ _ (.head _)).trans (Bool.eq_not_of_ne differs).symm
        let next := fun (v : Bool) => cont (choose v) ((k,v)::h) fun _ ok =>
          (ok _ _ (.head _)).trans (answers v).symm
        let yes ← next true
        let no ← next false
        return ⟨.ask k yes.val no.val,by
          intro p valid
          dsimp only [Diagram.read]
          cases ans : k.answer p
          · exact no.property p (valid.cons ans)
          · exact yes.property p (valid.cons ans)⟩
      else cont p h fun q valid => by
        by_cases same : k.answer q = b
        · exact same
        · exact (possible (valid.cons (Bool.eq_not_of_ne same)).representative).elim

def branch {P : RunPolicy → Prop} (h : History) (k : Question)
    (cont : (q : RunPolicy) → (hs : History) → Valid hs (fun p => k.answer p = k.answer q) → Result (PLift (Valid hs P))) :
    Result (PLift (Valid h P)) := do
  let d ← split (P := fun p (_ : Unit) => P p) h k (fun q hs same => do
    let ok ← cont q hs same
    return ⟨.value (),ok.down⟩)
  return ⟨d.property⟩

end ViveProofs.Concurrency.Decisions
