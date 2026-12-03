-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Workers

/-! A selected graph of reusable bodies consists of procedures from
    the original lookup, without generic parameters or key operations.
    Each retained instruction has its original lexical position. -/
namespace Vive.Core.KeyLower
open Result

def Keyless (proc : CheckedProc) := ∀ (pc : Nat) ins, proc.code[pc]? = some ins → keyOperand? ins = none

theorem reusable_parameters (h : reusableBody p q) : q.decl.params = [] := by
  simp only [reusableBody, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.1.1

theorem reusable_keys (h : reusableBody p q) : Keyless q := by
  simp only [reusableBody, Bool.and_eq_true] at h
  intro pc ins read
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp read
  have none_ := h.2
  simp only [Bool.not_eq_true'] at none_
  have checked := Array.any_eq_false.mp none_ pc bound
  cases key : keyOperand? q.code[pc] <;> simp [key] at *

private theorem loop {xs : List α} {step : α → σ → Result (ForInStep σ)}
    (done : forIn xs initial step = .ok result) (P : σ → Prop) (start : P initial)
    (moved : ∀ x a b, P a → step x a = .ok b → match b with | .done c | .yield c => P c) :
    P result := by
  induction xs generalizing initial with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨next, first, last⟩ := bind_ok done
    have valid := moved _ _ _ start first
    cases next
    · cases last; exact valid
    · exact ih last valid

private def waiting {α} (s : MProd (Option (Option Checked)) α) := ∀ g, s.1 ≠ some (some g)

theorem sourceGraphWith_workers {P : CheckedProc → Prop} (source : ∀ n q, find n = .ok q → reuse q → P q)
    (made : sourceGraphWith p find reuse all = .ok (some g)) :
    g.records = p.records ∧ g.byteData = p.byteData ∧ ∀ q ∈ g.procs, P q := by
  unfold sourceGraphWith at made
  obtain ⟨a, selected, made⟩ := bind_ok made
  have first : waiting a ∧ ∀ q ∈ a.2, P q := by
    refine loop selected (fun s => waiting s ∧ ∀ q ∈ s.2, P q) (by simp [waiting]) ?_
    intro inst buf next valid h
    dsimp only at h
    split at h
    · cases h
      exact ⟨by simp [waiting], valid.2⟩
    simp only [pure_bind] at h
    obtain ⟨q, got, h⟩ := bind_ok h
    split at h <;> cases h
    · exact ⟨by simp [waiting], List.forall_mem_cons.mpr ⟨source _ _ got (by assumption), valid.2⟩⟩
    · exact ⟨by simp [waiting], valid.2⟩
  cases stop : a.1 <;> simp only [stop, pure_bind] at made
  case some => cases made; exact (first.1 _ stop).elim
  obtain ⟨b, scanned, made⟩ := bind_ok made
  have last : waiting b := by
    refine loop scanned waiting (by simp [waiting]) ?_
    intro q buf next _ h
    obtain ⟨_, _, h⟩ := bind_ok h
    split at h <;> cases h <;> simp [waiting]
  cases stop : b.1 <;> simp only [stop, pure_bind] at made
  · cases made
    exact ⟨rfl, rfl, fun q hit => first.2 q (List.mem_reverse.mp hit)⟩
  · cases made; exact (last _ stop).elim

theorem sourceGraph_workers (made : sourceGraph? p all = .ok (some g)) :
    g.records = p.records ∧ g.byteData = p.byteData ∧ ∀ q ∈ g.procs, q ∈ p.procs ∧ reusableBody p q :=
  sourceGraphWith_workers (fun _ _ found ready => ⟨procedure_member found, ready⟩) made

/-- Selection either retains the discovered bodies or checks a newly
    generated program and returns a pruned subset of its workers. -/
theorem reachableNamed_origin (ok : Checked.reachableNamed p entry = .ok (graph, names)) :
    ∃ all, concreteInstances p entry = .ok all ∧
      (sourceGraph? p all = .ok (some graph) ∨
        ∃ wanted image checked, ConcreteImage.build p entry all wanted = .ok image ∧
          image.recheck = .ok checked ∧ Pruned checked graph) := by
  obtain ⟨all, found, ok⟩ := bind_ok ok
  obtain ⟨maybe, reused, done⟩ := bind_ok ok
  refine ⟨_, found, ?_⟩
  cases maybe with
  | some original => cases done; exact .inl reused
  | none =>
    rcases lowerInstances_build done with ⟨bad, _⟩ | h
    · contradiction
    · exact .inr h

end Vive.Core.KeyLower
