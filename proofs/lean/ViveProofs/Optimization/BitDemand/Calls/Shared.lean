-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Policy

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open WordFacts.Feedback (Unique candidate)
open Vive.Core.BitDemand (hasWide)

variable {g : Checked} {r : Round g fs} {q : CheckedProc} {plans : Vive.Core.BitDemand.Plans}

private theorem procedure (names : Unique g) (q_ : Worker g q) : proc (selected g root) q.decl.name = q :=
  candidate names q_.1 q_.2

theorem arity_eq (names : Unique g) (q_ : Worker g q) : arity (selected g root) q.decl.name = q.decl.args.length := by
  rw [arity,procedure names q_]

theorem Funded.input_size (names : Unique g) (q_ : Worker g q) (f : Funded (selected g root) r)
    (has : q.decl.name ∈ (selected g root).active) : (r.inputs.get! q.decl.name).size = q.decl.args.length := by
  rw [←(f.arguments _ has).size,initialInput,Array.size_replicate,arity_eq names q_]

theorem Funded.output_size (names : Unique g) (q_ : Worker g q) (f : Funded (selected g root) r)
    (has : q.decl.name ∈ (selected g root).active) (ok : Bool) :
    (returned (r.outputs.get! q.decl.name) ok).size = q.decl.args.length := by
  rw [←(f.returns _ has ok).size,initialOutput,Array.size_replicate,arity_eq names q_]

theorem Policy.supplied (x : r.inputs.contains n) :
    (Policy.shared r).entry n i = (r.inputs.get! n)[i]! := by
  unfold entry shared
  cases h : r.inputs[n]? <;> simp [getElem!_def,h,Std.HashMap.contains_eq_isSome_getElem?] at *

theorem Policy.unsupplied (x : ¬r.inputs.contains n) : (Policy.shared r).entry n i = all := by
  unfold entry shared
  cases h : r.inputs[n]? <;> simp [h,Std.HashMap.contains_eq_isSome_getElem?] at *

theorem consistent (names : Unique g) (has : r.inputs.contains q.decl.name) (q_ : Worker g q) :
    report (selected g root) r q.decl.name = (Policy.shared r).output fs q := by
  rw [report,wide names q_.1]
  unfold Policy.output Policy.shared
  simp only [has,↓reduceIte]
  rw [(selected g root).source,candidate names q_.1 q_.2]

theorem Joint.lookup (names : Unique g) (q_ : Worker g q) (h : Joint g root fs plans r) :
    plans.getD q.decl.name {} = ((Policy.shared r).output fs q).plan := by
  rw [Std.HashMap.getD_eq_getD_getElem?,h.plans q q_.1 q_.2]
  by_cases large : hasWide q
  · obtain ⟨big,active_⟩ := usedWide (root := root) q_.1 large q_.2
    rw [(h.stable.done _ active_).plan big,consistent names ((h.stable.funded.input _).mpr active_) q_]
    rfl
  · have small : q.decl.name ∉ (selected g root).wide := by
      change ¬(selected g root).wide.contains q.decl.name
      rwa [wide names q_.1]
    rw [h.stable.funded.plans _ small]
    simp [Policy.output,Worklist.observation,large]

theorem Funded.external (names : Unique g) (q_ : Worker g q) (f : Funded (selected g root) r)
    (live : external (selected g root) q.decl.name) (hit : i < q.decl.args.length) :
    (Policy.shared r).exits q.decl.name ok i = all := by
  unfold Policy.shared
  dsimp only
  split
  · rename_i supplied
    have seen := (f.input _).mp supplied
    have bits := (f.returns _ seen ok).bits i ((f.output_size names q_ seen ok).symm ▸ hit)
    have first : (initialOutput (selected g root) q.decl.name)[i]! = all := by
      rw [initialOutput,arity_eq names q_,if_pos live]
      simp [getElem!_def,hit]
    rw [first] at bits
    change (-1 : UInt64) &&& (r.outputs.get! q.decl.name).mask ok i = all at bits
    simpa using bits
  · rfl

theorem Joint.shared (names : Unique g) (h : Joint g root fs plans r) : Governed g root fs plans (.shared r) := by
  have f := h.stable.funded
  constructor
  · exact fun _ w => h.lookup names w
  · intro q w ms hit
    change r.inputs[q.decl.name]? = some ms at hit
    have supplied := (f.input q.decl.name).mp (by simp [Std.HashMap.contains_eq_isSome_getElem?,hit])
    simpa [getElem!_def,hit] using f.input_size names w supplied
  · exact fun _ w active_ _ _ i => f.external names w active_ i
  · intro q w i a formal
    by_cases seen : r.inputs.contains q.decl.name
    · have supplied := (f.input _).mp seen
      rw [←Policy.required _ _ _ formal,←consistent names seen w,Policy.supplied seen]
      apply (h.stable.done _ supplied).arguments
      rw [f.input_size names w supplied]
      exact (List.getElem?_eq_some_iff.mp formal).1
    · rw [Policy.unsupplied seen]
      exact .total
  · intro p q src dst args site ok i b bound input
    by_cases has : r.inputs.contains q.decl.name
    · have there := (f.input _).mp has
      have here := caller_active p src.1 src.2 site.client there
      let msg := Vive.Core.BitDemand.output ((Policy.shared r).result fs p).1 q.decl.name args
      have sent_ : msg ∈ (report (selected g root) r p.decl.name).calls := by
        rw [consistent names ((f.input _).mpr here) src]
        exact Policy.reported _ _ site has
      have covered := (h.stable.done _ here).replies msg sent_ ok i ((f.output_size names dst there ok).symm ▸ bound)
      dsimp only [msg] at covered
      rw [sent input] at covered
      simp only [Policy.shared,has,↓reduceIte]
      exact covered
    · simp only [Policy.shared,if_neg has]
      exact .total

theorem governed (names : Unique g) (root : String) (fs : Vive.Core.BitDemand.Formals) :
    ∃ policy, Governed g root fs (Vive.Core.BitDemand.program g root fs) policy := by
  rcases outcome names root fs with h|⟨r,h⟩
  · exact ⟨.full,h.full⟩
  · exact ⟨.shared r,h.shared names⟩

end ViveProofs.Optimization.BitDemand.Calls
