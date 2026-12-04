-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Layout.Values

/-! The actual dependency queue installs exactly its finite trace of layouts.
    The terminal check covers every indexed name. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

/-- The exact finite visit sequence, including the residual queue. -/
inductive Walk (parents : Parents) : TypeEnv → Queue → Nat → List String → TypeEnv → Queue → Prop
  | stop (done : q.ready.size ≤ i) : Walk parents e q i [] e q
  | step (live : i < q.ready.size)
      (tail : Walk parents (install e q.ready[i]) (q.release parents q.ready[i]) (i+1) xs out final_) :
      Walk parents e q i (q.ready[i] :: xs) out final_

theorem Walk.run_eq (w : Walk ps e q i xs end_ final_) :
    run ps e q i = finish final_.pending end_.layouts := by
  induction w with
  | stop done => rw [run,dif_neg (Nat.not_lt.mpr done)]
  | step live _ ih => rw [run,dif_pos live];exact ih

open Lean.Order
open scoped Vive.Analysis.ResultOrder

private def Traces (ps : Parents) (e : TypeEnv) (q : Queue) (i : Nat) (result : Except String LayoutTable) :=
  ∀ layouts, result = .ok layouts → ∃ xs end_ final_, Walk ps e q i xs end_ final_ ∧ finish final_.pending end_.layouts = .ok layouts

private theorem traces (ps : Parents) : ∀ e q i, Traces ps e q i (run ps e q i) := by
  let point := Traces ps
  let row := fun e q (f : Nat → Except String LayoutTable) => ∀ i, point e q i (f i)
  let env := fun e (f : Queue → Nat → Except String LayoutTable) => ∀ q, row e q (f q)
  apply run.fixpoint_induct ps (fun f => ∀ e, env e (f e))
  · apply admissible_pi_apply env
    intro e
    apply admissible_pi_apply (row e)
    intro q
    apply admissible_pi_apply (point e q)
    intro i
    apply admissible_flatOrder
    intro _ h
    cases h
  intro f ih e q i layouts eq
  dsimp only at eq
  split at eq
  · rename_i live
    obtain ⟨_,_,_,tail,done⟩ := ih _ _ _ _ eq
    exact ⟨_,_,_,.step live tail,done⟩
  · exact ⟨_,_,_,.stop (by omega),eq⟩

theorem run_iff : run ps e q i = .ok layouts ↔
    ∃ xs end_ final_, Walk ps e q i xs end_ final_ ∧ finish final_.pending end_.layouts = .ok layouts := by
  exact ⟨traces _ _ _ _ _,fun ⟨_,_,_,w,h⟩ => w.run_eq.trans h⟩

private def check (layouts : LayoutTable) (_ : Unit) (pair : String × Nat) : Except String Unit :=
  if layouts.contains pair.1 then pure () else throw pair.1

private theorem check_all (xs : List (String × Nat)) :
    xs.foldlM (check ls) () = .ok () ↔ ∀ entry ∈ xs, entry.1 ∈ ls := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    rw [List.foldlM_cons,check,List.forall_mem_cons]
    by_cases mem : x.1 ∈ ls
    · rw [if_pos (Std.HashMap.mem_iff_contains.mp mem),pure_bind,ih]
      simp [mem]
    · rw [if_neg (mt Std.HashMap.mem_iff_contains.mpr mem)]
      simp [bind,Except.bind,pure,mem]

theorem finish_iff : finish pending ls = .ok result ↔ ls = result ∧ ∀ k ∈ pending, k ∈ ls := by
  rw [finish,Std.HashMap.foldM_eq_foldlM_toList]
  change (pending.toList.foldlM (check ls) () >>= fun _ => pure ls) = .ok result ↔ _
  have all : (∀ pair ∈ pending.toList, pair.1 ∈ ls) ↔ ∀ k ∈ pending, k ∈ ls := by
    constructor
    · intro h k hk
      exact h (k,pending[k]) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (Std.HashMap.getElem?_eq_some_getElem (h' := hk)))
    · rintro h ⟨k,v⟩ m
      have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp m
      exact h k (by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit])
  rw [←all,←check_all]
  cases pending.toList.foldlM (check ls) () <;> simp [bind,Except.bind,pure,Except.pure]

private theorem checked_list (xs : List (String × Nat)) (ls : LayoutTable) :
    (xs.foldlM (check ls) () >>= fun _ => pure ls) =
      match (xs.map Prod.fst).find? (!ls.contains ·) with
      | some n => .error n
      | none => .ok ls := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldlM_cons,check,List.map_cons,List.find?_cons]
    cases yes : ls.contains p.1 <;> simp [yes,bind,Except.bind,pure,Except.pure] at *
    exact ih

theorem finish_result (ns : Counts) (ls : LayoutTable) :
    finish ns ls = match ns.keys.find? (!ls.contains ·) with
      | some n => .error n
      | none => .ok ls := by
  unfold finish
  rw [Std.HashMap.foldM_eq_foldlM_toList,←Std.HashMap.map_fst_toList_eq_keys]
  exact checked_list ns.toList ls

theorem finish_missing (failed : finish pending ls = .error n) : n ∈ pending ∧ n ∉ ls := by
  rw [finish_result] at failed
  cases first : pending.keys.find? (!ls.contains ·) <;> rw [first] at failed
  · cases failed
  cases Except.error.inj failed
  exact ⟨Std.HashMap.mem_keys.mp (List.mem_of_find?_eq_some first),
    by simpa [Std.HashMap.mem_iff_contains] using List.find?_some first⟩

theorem layout_iff (input : TypeEnv) :
    layoutValues input = .ok layouts ↔ ∃ idx xs end_ final_, index (valueTypes input) = .ok idx ∧
      Walk idx.parents (valueTypes input) idx.queue 0 xs end_ final_ ∧
      end_.layouts = layouts ∧ ∀ k ∈ final_.pending, k ∈ layouts := by
  have expand (idx : Index) : run idx.parents (valueTypes input) idx.queue 0 = .ok layouts ↔
      ∃ xs end_ final_, Walk idx.parents (valueTypes input) idx.queue 0 xs end_ final_ ∧
        end_.layouts = layouts ∧ ∀ k ∈ final_.pending, k ∈ layouts := by
    rw [run_iff]
    simp only [finish_iff]
    constructor <;> rintro ⟨xs,e,q,w,rfl,h⟩ <;> exact ⟨xs,e,q,w,rfl,h⟩
  simp only [exists_and_left,←expand]
  unfold layoutValues
  cases build : index (valueTypes input) with
  | error _ => simp [build,bind,Except.bind,pure,Except.pure]
  | ok idx =>
    cases done : run idx.parents (valueTypes input) idx.queue 0 <;> simp [build,done,bind,Except.bind,pure,Except.pure]

end ViveProofs.Surface.Layout.Order
