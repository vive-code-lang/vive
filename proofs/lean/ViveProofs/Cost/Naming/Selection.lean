-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Result
import Vive.Surface.Program
import ViveProofs.Surface.CheckedIndex

/-! The standalone export input contains exactly the selected value names. -/
namespace ViveProofs.Cost.Naming.Selection

open Vive Vive.Surface
open Analysis.Reachable
open Program (exportCallees)

theorem callees {functions : FunctionIndex} (ok : exportCallees functions name = .ok next) :
    ∃ f, functions[name]? = some f ∧ ∀ k, k ∈ next ↔ k ∈ f.calls ∧ k ∈ functions := by
  unfold exportCallees at ok
  split at ok
  · rename_i f hit
    cases Except.ok.inj ok
    exact ⟨f,hit,by simp [Std.HashMap.mem_iff_contains]⟩
  · contradiction

/-- Starting without cached facts, the shared traversal visits precisely the
    checked names on paths from the supplied roots. -/
private theorem closure {functions : FunctionIndex} {keys : List String}
    (ok : extendFromRoots keys (exportCallees functions) {} = .ok found) :
    (∀ n, n ∈ found ↔ Reach keys (exportCallees functions) n) ∧ (∀ n ∈ found, n ∈ functions) := by
  unfold extendFromRoots at ok
  obtain ⟨out,run,done⟩ := Core.Result.bind_ok ok
  cases Except.ok.inj done
  change foldFromRoots keys id (exportCallees functions) (fun _ _ => ()) () = .ok out at run
  obtain ⟨order,scan,matches_⟩ := foldFromRoots_order run
  change reachableFromRoots keys (exportCallees functions) = .ok order at scan
  obtain ⟨_,exact_,expanded⟩ := reachableFromRoots_exact scan
  have mem (n : String) : n ∈ out.members ↔ n ∈ order := by
    rw [Std.HashSet.mem_iff_contains,matches_.1,List.contains_iff_mem]
  refine ⟨fun n => (mem n).trans (exact_ n),fun n known => ?_⟩
  obtain ⟨_,next,_⟩ := expanded n ((mem n).mp known)
  obtain ⟨_,hit,_⟩ := callees next
  simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]

/-- Traversal terminates successfully for every well-named list of roots,
    including recursive graphs and roots repeated across export requests. -/
theorem known_roots {functions : FunctionIndex} {keys : List String} :
    (∃ found, extendFromRoots keys (exportCallees functions) {} = .ok found) ↔
      ∀ k ∈ keys, k ∈ functions := by
  constructor
  · rintro ⟨_,ok⟩ k mem
    obtain ⟨reach,known⟩ := closure ok
    exact known k ((reach k).mpr (.root mem))
  · intro roots
    rw [extendFromRoots_iff (by simp [Closed]),admits_iff_finite_solution]
    refine ⟨functions.keys,fun k h => Std.HashMap.mem_keys.mpr (roots k h),fun k h => ?_⟩
    have live := Std.HashMap.mem_keys.mp h
    have has : (functions[k]?).isSome := by simp [live]
    obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp has
    refine ⟨f.calls.toList.filter functions.contains,by simp [exportCallees,hit,pure,Except.pure],?_⟩
    intro child got
    exact Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_contains.mpr (List.mem_filter.mp got).2)

open Program (Bindings)

private theorem assigned (b : Bindings) (f : CheckedFunction) (k : String) :
    k ∈ (Bindings.assign env functions live b f).names ↔
      k ∈ b.names ∨ f.decl.name.text = k ∧ k ∈ live := by
  unfold Bindings.assign
  by_cases eq : f.decl.name.text = k
  · subst k
    by_cases hit : f.decl.name.text ∈ live <;>
      simp [Std.HashSet.mem_iff_contains] at hit <;> simp [hit,Std.HashSet.mem_iff_contains]
  · simp only [eq,false_and,or_false]
    split <;> simp [Std.HashMap.mem_insert,eq]

private theorem assigned_all (fs : List CheckedFunction) (b : Bindings) (k : String) :
    k ∈ (fs.foldl (Bindings.assign env functions live) b).names ↔
      k ∈ b.names ∨ (∃ f ∈ fs, f.decl.name.text = k) ∧ k ∈ live := by
  induction fs generalizing b with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons,ih,assigned]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

/-- The symbol table prepared for standalone value exports covers exactly
    the requested entries and their transitive calls in the checked table. -/
theorem symbols {p : Vive.Surface.Program} {entries : Array String}
    (ok : p.exportInputs entries dir = .ok input) (k : String) :
    k ∈ input.symbols ↔ Reach entries.toList (exportCallees (checkedIndex p.exportFunctions)) k := by
  unfold Program.exportInputs at ok
  simp only [pure_bind] at ok
  obtain ⟨live,ran,rest⟩ := Core.Result.bind_ok ok
  obtain ⟨selected,known⟩ := closure ran
  have keys : (∃ f ∈ p.exportFunctions, f.decl.name.text = k) ∧ k ∈ live ↔
      Reach entries.toList (exportCallees (checkedIndex p.exportFunctions)) k := by
    rw [← selected k]
    exact ⟨And.right,fun found => ⟨(ViveProofs.Surface.CheckedIndex.named ..).mp (known k found),found⟩⟩
  split at rest
  case' isFalse => obtain ⟨_,_,rest⟩ := Core.Result.bind_ok rest
  all_goals
    obtain ⟨_,_,ready⟩ := Core.Result.bind_ok rest
    cases Except.ok.inj ready
    simpa [Export.Input.prepare,←Array.foldl_toList,assigned_all] using keys

end ViveProofs.Cost.Naming.Selection
