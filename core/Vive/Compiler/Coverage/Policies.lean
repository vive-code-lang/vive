-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Program
import Vive.Core.CallEffects.Paths

/-! The public concurrent and isolated call verdicts describe every
    finite path of feasible call sites from the selected root. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

namespace Policy

def Materialized (p : Checked) : Prop :=
  ∀ q ∈ p.procs, q.decl.params = [] ∧ q.decl.isMethod = false

def Concrete (p : Checked) : Prop := p.methods = [] ∧ Materialized p

/-- No feasible invocation chain from the concrete root reaches a
    violating declaration, including any reachable provider. -/
def Permitted (p : Checked) (root : String) (policy : Core.CallPolicy) : Prop :=
  Materialized p ∧ ¬ policy.Excludes p root

theorem concrete_iff (p : Checked) :
    (p.methods.isEmpty && p.procs.all (fun q => q.decl.params.isEmpty && !q.decl.isMethod)) = true ↔ Concrete p := by
  simp [Concrete,Materialized]

theorem materialized_iff (p : Checked) :
    p.procs.all (fun q => q.decl.params.isEmpty && !q.decl.isMethod) = true ↔ Materialized p := by
  simp [Materialized]

private theorem permitted_iff (concrete : Materialized p) (issued : p.callRestrictions [] policy = .ok r) :
    Permitted p root policy ↔ r.blocked.contains root = false := by
  simp only [Permitted,concrete,true_and,
    ← Checked.restrictions_exact issued,Std.HashSet.mem_iff_contains,Bool.not_eq_true]

theorem callPolicy_iff {report : Value} (run : callPolicy graph root policy = .ok report) :
    field? report "status" = some (.string "proved") ↔ Permitted graph root policy := by
  by_cases concrete : Materialized graph
  · simp only [callPolicy,(materialized_iff graph).mpr concrete,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
    split at run
    · cases run
    rename_i r derived
    rw [permitted_iff concrete derived]
    split at run
    · rename_i denied
      simp only [pure_bind] at run
      obtain ⟨_,_,run⟩ := Result.bind_ok run
      split at run <;> cases Except.ok.inj run
      · change (some (Value.string "refuted") = some (.string "proved")) ↔ _
        simp [denied]
      · change (some (Value.string "unsupported") = some (.string "proved")) ↔ _
        simp [denied]
    · cases Except.ok.inj run
      change (some (Value.string "proved") = some (.string "proved")) ↔ _
      simp_all
  · have abstract := mt (materialized_iff graph).mp concrete
    simp only [callPolicy,Bool.eq_false_iff.mpr abstract,Bool.not_false,Bool.false_eq_true,↓reduceIte] at run
    cases Except.ok.inj run
    change (some (Value.string "unsupported") = some (.string "proved")) ↔ _
    refine iff_of_false (by simp) ?_
    exact fun h => concrete h.1

end Policy

theorem IssuedClaims.policies (h : IssuedClaims p e d brief output i) :
    ∃ w a, callPolicy h.graph d.name .concurrent = .ok w ∧ callPolicy h.graph d.name .isolated = .ok a ∧
      h.rows.lookup "workerSafety" = some w ∧ h.rows.lookup "isolation" = some a := by
  have run := h.read
  unfold proofRows at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨w,worker,run⟩ := Result.bind_ok run
  obtain ⟨a,alone,run⟩ := Result.bind_ok run
  refine ⟨w,a,worker,alone,?_⟩
  generalize h.rows = out at run ⊢
  cases Except.ok.inj run
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨rfl,rfl⟩

theorem IssuedClaims.workerSafety_iff (h : IssuedClaims p e d brief output i) :
    verdictAt? output i "workerSafety" = some (.string "proved") ↔ Policy.Permitted h.graph d.name .concurrent := by
  obtain ⟨_,_,worker,_,field,_⟩ := h.policies
  rw [h.verdict,verdict?,field]
  exact Policy.callPolicy_iff worker

theorem IssuedClaims.isolation_iff (h : IssuedClaims p e d brief output i) :
    verdictAt? output i "isolation" = some (.string "proved") ↔ Policy.Permitted h.graph d.name .isolated := by
  obtain ⟨_,_,_,alone,_,field⟩ := h.policies
  rw [h.verdict,verdict?,field]
  exact Policy.callPolicy_iff alone

end Vive.Compiler.Coverage
