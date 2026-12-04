-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Poll
import Vive.Analysis.Infinite

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Analysis (Infinite)

/-- The outstanding supplier either answers, reports an error,
    or updates the host state on an infinite sequence of waits. -/
inductive Reports (ask : σ → Result (Option Effect × σ)) : σ → String → Prop where
  | error (label : ask s = .error msg) : Reports ask s msg
  | wait (hold : ask s = .ok (none,u)) (then_ : Reports ask u msg) : Reports ask s msg

def Spins (ask : σ → Result (Option Effect × σ)) := Infinite fun s u => ask s = .ok (none,u)

theorem Settles.available (yes : Settles f s v z) (bad : Reports f s msg) : False := by
  induction yes with
  | reply h => cases bad <;> simp_all
  | wait h _ ih => cases bad <;> simp_all

theorem Settles.finite (yes : Settles f s v z) (inf : Spins f s) : False := by
  induction yes with
  | reply h =>
    obtain ⟨_,hold,_⟩ := Infinite.tail inf
    rw [h] at hold
    cases hold
  | wait h _ ih =>
    obtain ⟨_,hold,tail⟩ := Infinite.tail inf
    cases Except.ok.inj (hold.symm.trans h)
    exact ih tail

theorem Reports.finite (bad : Reports f s msg) (inf : Spins f s) : False := by
  induction bad with
  | error h =>
    obtain ⟨_,hold,_⟩ := Infinite.tail inf
    rw [h] at hold
    cases hold
  | wait h _ ih =>
    obtain ⟨_,hold,tail⟩ := Infinite.tail inf
    cases Except.ok.inj (hold.symm.trans h)
    exact ih tail

theorem failed_iff {f : σ → Result (Option Effect × σ)} :
    (¬∃ v z, Settles f s v z) ↔ (∃ msg, Reports f s msg) ∨ Spins f s := by
  constructor
  · intro no
    by_cases bad : ∃ msg, Reports f s msg
    · exact .inl bad
    right
    let pending (x : σ) := (¬∃ v z, Settles f x v z) ∧ ¬∃ msg, Reports f x msg
    apply Infinite.coinduct (live := pending) ⟨no,bad⟩
    rintro t ⟨no,bad⟩
    cases hit : f t with
    | error msg => exact (bad ⟨_,.error hit⟩).elim
    | ok r =>
      obtain ⟨v,u⟩ := r
      cases v with
      | some val => exact (no ⟨val,u,.reply hit⟩).elim
      | none =>
        refine ⟨u,?_,?_,?_⟩
        · rfl
        · rintro ⟨v,z,done⟩
          exact no ⟨v,z,.wait hit done⟩
        · rintro ⟨msg,gave⟩
          exact bad ⟨msg,.wait hit gave⟩
  · rintro (⟨msg,bad⟩|inf) ⟨_,_,done⟩
    · exact done.available bad
    · exact done.finite inf

end ViveProofs.Scheduling.Admission.Dynamic.External
