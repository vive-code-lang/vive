-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Limits
import ViveProofs.Cost.Export

/-! Reachability under the inline threshold gives exact unrolled frame counts
    for every descendant, and hence a call charge for the emitter. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Surface.CallPlan (Calls analyze)

def frames (g : Calls) (entry n : String) := (analyze g entry).counts.getD n 0

theorem fits_tree (small : Export.Small g entry) (reach : CallPlan.Reaches g entry n) :
    CallPlan.Expansion g n (frames g entry n) ∧ frames g entry n ≤ Surface.CallPlan.expansions := by
  obtain ⟨k,e,bnd⟩ := small
  obtain ⟨m,sub,lower⟩ := e.descend reach
  obtain ⟨z,other,eq⟩ := CallPlan.estimate ((CallPlan.finite_iff ..).mpr ⟨k,e⟩) reach
  have same := other.unique sub
  have id_ : frames g entry n = m := by
    rw [frames,Std.HashMap.getD_eq_getD_getElem?,eq,Option.getD_some,same]
    unfold Surface.CallPlan.Traversal.cap; omega
  rw [id_]
  exact ⟨sub,Nat.le_trans lower bnd⟩

private theorem forest (ps : CallPlan.Expansions g xs k) (measure : String→Nat)
    (ok : ∀ x ∈ xs, CallPlan.Expansion g x (measure x)) : k = weight measure xs := by
  induction xs generalizing k with
  | nil => cases ps; rfl
  | cons x xs ih =>
    cases ps with
    | cons first rest =>
      rw [Worklist.weight_cons,first.unique (ok _ List.mem_cons_self),ih rest (List.forall_mem_cons.mp ok).2]

theorem clones (small : Export.Small g entry) (mem : n ∈ (analyze g entry).order.toList) :
    frames g entry n = weight (frames g entry) (CallPlan.children g n) + 1 := by
  have reach := (CallPlan.reachable ..).mp mem
  have tree := (fits_tree small reach).1
  generalize frames g entry n = k at tree ⊢
  cases tree with
  | body all =>
    rw [forest all (frames g entry) (fun _ link => (fits_tree small (reach.next link)).1)]

theorem read_decl {ds : Export.Declarations} {n : String} (known : ds[n]? = some d) : ds.get! n = d := by
  simp [Std.HashMap.getElem!_eq_get!_getElem?,known]

theorem local_refs (g : Calls) (rate : String → Nat) (ls : List Line)
    (good : ∀ n, rate n ≠ 0 → n ∈ g ∧ Source.Targets.name n = n) :
    weight rate (Export.calls ls) ≤ weight rate ((ls.flatMap (fun l => Source.Targets.names l.words)).filter g.contains) := by
  induction ls with
  | nil => simp [Export.calls]
  | cons line tail ih =>
    have one : weight rate (Export.direct line.words) ≤ weight rate ((Source.Targets.names line.words).filter g.contains) := by
      have take (n : String) (here : n ∈ Export.direct line.words) :
          rate n ≤ weight rate ((Source.Targets.names line.words).filter g.contains) := by
        by_cases zero : rate n = 0
        · rw [zero]; exact Nat.zero_le _
        obtain ⟨key,bare⟩ := good n zero
        exact member_le rate (List.mem_filter.mpr ⟨Export.direct_target bare here,Std.HashMap.mem_iff_contains.mp key⟩)
      unfold Export.direct
      split
      · rename_i key xs eq
        simpa only [Worklist.weight_cons,Worklist.weight_nil,Nat.add_zero] using take key (by rw [Export.direct,eq]; exact List.mem_cons_self)
      exact Nat.zero_le _
    simp only [Export.calls,List.flatMap_cons,List.filter_append,Worklist.weight_append]
    exact Nat.add_le_add one ih

theorem smaller {xs : List α} {f g : α → Nat} (le_ : ∀ x ∈ xs, f x ≤ g x) : weight f xs ≤ weight g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact Nat.add_le_add (le_ x List.mem_cons_self) (ih (List.forall_mem_cons.mp le_).2)

/-- A raw direct call is one occurrence in the normalized physical
    graph whenever its exact spelling names a local declaration. -/
theorem covered_frames (p : Export.Prepared i g) (aligned : Export.Indexed i.frameIndex)
    (small : Export.Small (Export.physicalCalls i) i.entry) (portions : String → Nat)
    (bound : ∀ x, portions x ≤ frames (Export.physicalCalls i) i.entry x)
    (normal : ∀ x, portions x ≠ 0 → x ∈ i.frameIndex.declarations → Source.Targets.name x = x)
    (here : n ∈ g.physical.order.toList) (found : g.decls[n]? = some d) :
    weight portions (Export.calls d.body.toList) + 1 ≤ frames (Export.physicalCalls i) i.entry n := by
  let src := Export.physicalCalls i
  let count := frames src i.entry
  have inside (x) (nz : portions x ≠ 0) : x ∈ src ∧ Source.Targets.name x = x := by
    have pos : count x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero nz) (bound x))
    have has : x ∈ (analyze src i.entry).order.toList := by
      apply CallPlan.present.mpr
      cases e : (analyze src i.entry).counts[x]?
      · simp [count,frames,Std.HashMap.getD_eq_getD_getElem?,e] at pos
      unfold CallPlan.known; rw [e]; rfl
    have decl := p.reached aligned (p.physical ▸ has)
    exact ⟨(aligned.keys _).mpr decl,normal _ nz decl⟩
  have per := local_refs src portions d.body.toList inside
  have kids : src.getD n #[] = callsOf d := by
    rw [p.decls] at found
    change i.frameIndex.physical.getD n #[] = _
    rw [Std.HashMap.getD_eq_getD_getElem?,aligned.edges,found]; rfl
  rw [←Export.calls_of,←kids] at per
  rw [p.physical] at here
  rw [clones small here]
  exact Nat.add_le_add_right (Nat.le_trans per (smaller (fun x _=>bound x))) 1

theorem frames_fit (p : Export.Prepared i g) (aligned : Export.Indexed i.frameIndex) (normal : Export.Bare i.frameIndex)
    (small : Export.Small (Export.physicalCalls i) i.entry)
    (here : n ∈ g.physical.order.toList) (found : g.decls[n]? = some d) :
    let count := frames (Export.physicalCalls i) i.entry
    weight count (Export.calls d.body.toList) + 1 ≤ count n ∧ count n ≤ Surface.CallPlan.expansions := by
  refine ⟨covered_frames p aligned small _ (fun _=>Nat.le_refl _) (fun x _=>normal x) here found,?_⟩
  rw [p.physical] at here
  exact (fits_tree small ((CallPlan.reachable ..).mp here)).2

end ViveProofs.Cost.Inlining
