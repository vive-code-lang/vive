-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame

namespace Vive.Core.CallFrame
open Analysis.Reachable

private theorem drain_greatest (good : closed lookup a)
    (domain : ∀ i ∈ scope, children lookup i ⊆ scope) (initial : Extends scope a plan) :
    Extends scope a (drain lookup back plan todo queued) := by
  have remove {q : Plan} {k : Claim} (contains : Extends scope a q) (bad : checks lookup q k = false) :
      Extends scope a (q.erase k) := by
    intro c site has
    have ne : c ≠ k := by
      intro eq
      subst c
      have ok := List.all_eq_true.mp good _ (Std.HashSet.mem_toList.mpr has)
      have current := extends_check ok (fun k' use mem => contains k' (domain _ site use) mem)
      rw [bad] at current
      contradiction
    simpa [ne,Ne.symm ne] using contains c site has
  fun_induction drain lookup back plan todo queued
  · rw [drain]; exact initial
  · rename_i bad rest ih
    rw [drain,dif_pos bad]
    exact ih (remove initial bad.2)
  · rename_i h ih
    rw [drain,dif_neg h]
    exact ih initial

/-- A formal is demanded at a site or by forwarding a demanded formal. -/
abbrev Demanded (lookup : Bodies) (needs : List Formal) := Reach needs fun k => .ok (children lookup k)

abbrev Requested (p : Checked) := Demanded (bodies p) (p.procs.flatMap fun q => demands q.code)

private theorem nonempty_roots (h : Demanded lookup needs f) : needs.isEmpty = false := by
  induction h with
  | root mem => cases needs <;> simp_all
  | step _ _ _ ih => exact ih

private theorem drain_subset : k ∈ drain lookup back plan todo queued → k ∈ plan := by
  fun_induction drain lookup back plan todo queued
  · rw [drain]; exact id
  · rename_i h _ ih
    rw [drain,dif_pos h]; exact fun m => (Std.HashSet.mem_erase.mp (ih m)).2
  · rename_i h ih
    rw [drain,dif_neg h]; exact ih

/-- No successful claim can arise outside the discovered forwarding graph. -/
theorem inferFrom_reached (hit : k ∈ inferFrom lookup needs) : Demanded lookup needs (formal k) := by
  simp only [inferFrom,discoveryIndex_eq] at hit
  split at hit
  · simp at hit
  have found := drain_subset hit
  simp only [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem] at found
  obtain ⟨i,mem,out⟩ := List.mem_flatMap.mp found
  cases d : discovery lookup needs with
  | error _ => simp [d,Except.toOption] at mem
  | ok xs =>
    simp only [d,Except.toOption,Option.getD_some] at mem
    have asked := ((reachableFromRoots_exact d).2.1 i).mp mem
    rcases (by simpa [exits] using out : k = (i.1,i.2,true) ∨ k = (i.1,i.2,false)) with rfl|rfl <;> exact asked

theorem inferFrom_greatest_reached (discovery_ : discovery lookup needs = .ok work) (asked : Demanded lookup needs (formal k))
    (valid : closed lookup plan) (contains : k ∈ plan) : k ∈ inferFrom lookup needs := by
  obtain ⟨_,exact_,more⟩ := reachableFromRoots_exact discovery_
  have nonempty := nonempty_roots asked
  have initial : Extends work plan (Std.HashSet.ofList (work.flatMap exits)) := by
    rintro ⟨name,i,side⟩ needed _
    simp only [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap]
    exact ⟨(name,i),needed,by cases side <;> simp [exits]⟩
  have closed_ : ∀ f ∈ work, children lookup f ⊆ work := by
    intro f h
    obtain ⟨_,ok,subs⟩ := more _ h
    cases Except.ok.inj ok
    exact subs
  simp only [inferFrom,discoveryIndex_eq,nonempty,Bool.false_eq_true,↓reduceIte,discovery_,Except.toOption,Option.getD_some]
  exact drain_greatest valid closed_ initial _ ((exact_ _).mpr asked) contains

theorem inferFrom_greatest (discovery_ : discovery lookup needs = .ok work) (asked : formal k ∈ needs)
    (valid : closed lookup plan) (contains : k ∈ plan) : k ∈ inferFrom lookup needs :=
  inferFrom_greatest_reached discovery_ (.root asked) valid contains

/-- Two successful discoveries agree on claims for formals reached by both. -/
theorem inferFrom_agrees (left : ∃ order, discovery lookup xs = .ok order)
    (right : ∃ order, discovery lookup ys = .ok order)
    (x : Demanded lookup xs (formal k)) (y : Demanded lookup ys (formal k)) :
    k ∈ inferFrom lookup xs ↔ k ∈ inferFrom lookup ys := by
  obtain ⟨_,left⟩ := left
  obtain ⟨_,right⟩ := right
  exact ⟨inferFrom_greatest_reached right y (inferredFrom_closed _ _),
    inferFrom_greatest_reached left x (inferredFrom_closed _ _)⟩

theorem inferFrom_full : k ∈ inferFrom (bodies p) needs ↔ Demanded (bodies p) needs (formal k) ∧
    ∃ plan, validates p plan ∧ k ∈ plan := by
  constructor
  · exact fun hit => ⟨inferFrom_reached hit,_,inferredFrom_valid _ _,hit⟩
  rintro ⟨reached,_,ok,mem⟩
  obtain ⟨_,done⟩ := discovered p needs
  exact inferFrom_greatest_reached done reached ok mem

theorem infer_full : k ∈ infer p ↔ Requested p (formal k) ∧ ∃ plan, validates p plan ∧ k ∈ plan :=
  inferFrom_full

/-- A promise survives the worklist exactly when *some* closed set of
    preservation facts establishes it. This includes mutually recursive
    forwarding; there is no iteration or call-depth bound. -/
theorem inferFrom_iff (asked : formal k ∈ needs) :
    k ∈ inferFrom (bodies p) needs ↔ ∃ plan, validates p plan ∧ k ∈ plan := by
  rw [inferFrom_full]
  exact and_iff_right (.root asked)

theorem infer_iff (site : q ∈ p.procs) (needed : formal k ∈ demands q.code) :
    k ∈ infer p ↔ ∃ plan, validates p plan ∧ k ∈ plan :=
  inferFrom_iff (List.mem_flatMap.mpr ⟨q,site,needed⟩)

end Vive.Core.CallFrame
