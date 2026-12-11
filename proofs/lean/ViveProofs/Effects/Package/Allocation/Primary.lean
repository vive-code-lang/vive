-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Inputs

/-! Secondary lanes can only claim unused labels. The first
    lane of a nonempty input group keeps its authored name. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

private theorem add_reserves {s : Slots} {primary : Bool} {f : Vive.Source.Formal} (name : String) (holds : Reserved s.labels name)
    (other : primary → name ≠ f.name) : Reserved (s.add f primary).1.labels name := by
  have ne := preserves holds other
  unfold Reserved Slots.add
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,if_neg (Ne.symm ne)]
  exact holds

private theorem kept (rows : List Nat) (start : Group) (h : Reserved start.1.labels name) (sep : name ≠ hint) :
    Reserved (rows.foldl (fun g i => addLane g hint carrier live mode i) start).1.labels name := by
  induction rows generalizing start with
  | nil => exact h
  | cons idx _ ih =>
    apply ih
    unfold addLane
    dsimp only
    apply add_reserves name h
    simp only [Bool.and_eq_true,beq_iff_eq]
    rintro ⟨_,rfl⟩
    exact sep

theorem group_keeps {s : Slots} (h : Reserved s.labels k) (ne : k ≠ hint) : Reserved (s.group hint carrier n live mode).1.labels k := by
  unfold Slots.group
  rw [←Array.foldl_toList]
  exact kept _ _ h ne

private theorem retained (rows : List Nat) (start : Group) (h : start.2[0]? = some name) :
    (rows.foldl (fun g i => addLane g hint carrier live mode i) start).2[0]? = some name := by
  induction rows generalizing start with
  | nil => exact h
  | cons idx _ ih =>
    apply ih
    change (start.2.push _)[0]? = some name
    have b : 0 < start.2.size := (Array.getElem?_eq_some_iff.mp h).choose
    rw [Array.getElem?_push,if_neg (Nat.ne_of_lt b),h]

theorem group_first {s : Slots} (h : Reserved s.labels name) (size : 0 < width) :
    (s.group name carrier width true mode).2[0]? = some name := by
  have wanted : choose s.labels name true = name := prefer (.inr ⟨h,rfl⟩)
  cases width with
  | zero => cases size
  | succ k =>
    unfold Slots.group
    rw [←Array.foldl_toList,Array.toList_range,List.range_succ_eq_map,List.foldl_cons]
    apply retained
    change #[choose s.labels name true][0]? = some name
    rw [wanted]
    rfl

theorem reserve_contains {args : Array (String × Ty)} (h : (args.toList.map Prod.fst).Nodup) (member : k ∈ args.toList.map Prod.fst) :
    Reserved (reserve args).labels k := by
  unfold Reserved reserve
  apply Std.HashMap.getElem?_ofList_of_mem (k := k) (by simp)
  · rw [List.pairwise_map]
    simpa [List.Nodup,List.pairwise_map] using h
  · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨_,mem,rfl⟩

open Vive.Surface.Package.Plan (Arguments argument arguments)

def expected (e : TypeEnv) (v : Param) := if inputSize e v = 0 then none else some (inputName v)
def heads (groups : Array (Array String)) := groups.toList.map fun g => g[0]?

private theorem first_word (s : Slots) (h : Reserved s.labels n) (width) :
    (s.group n c width true mode).2[0]? = if width = 0 then none else some n := by
  split
  · rename_i eq; subst width; rfl
  · exact group_first h (by omega)

private theorem held (args : Arguments) (h : Reserved args.slots.labels (inputName v)) :
    heads (argument env ty loans args v).groups = heads args.groups ++ [expected env v] := by
  obtain ⟨c,_,gs⟩ := argument_lanes env ty loans args v
  rw [gs]
  simp [heads,first_word args.slots h,expected]

private theorem stable (args : Arguments) (h : Reserved args.slots.labels k) (other : k ≠ inputName v) :
    Reserved (argument env ty loans args v).slots.labels k := by
  obtain ⟨c,slots,_⟩ := argument_lanes env ty loans args v
  rw [slots]
  exact group_keeps h other

private theorem kept_heads (xs : List Param) (a : Arguments) (distinct : (xs.map inputName).Nodup)
    (claimed : ∀ k ∈ xs.map inputName, Reserved a.slots.labels k) :
    heads (xs.foldl (argument env ty loans) a).groups = heads a.groups ++ xs.map (expected env) := by
  induction xs generalizing a with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have previous := claimed (inputName v) (by simp)
    have later k (m : k ∈ vs.map inputName) : Reserved (argument env ty loans a v).slots.labels k :=
      stable a (claimed k (.tail _ m)) (fun eq => fresh (eq ▸ m))
    rw [List.foldl_cons,ih _ rest later,held _ previous,List.append_assoc]
    rfl

theorem labels (ty : FunctionType) (arity : ty.params.size = ty.modes.size) :
    (params ty).toList.map inputName = ty.params.toList.map Prod.fst := by
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  apply Array.ext (by simp [params,arity])
  intro i a b
  simp [params,inputName]

theorem takes_first {ty : FunctionType} (unique : (ty.params.toList.map Prod.fst).Nodup) (arity : ty.params.size = ty.modes.size) :
    heads (arguments env ty sym).groups = (params ty).toList.map (expected env) := by
  have same := labels ty arity
  let init : Arguments := {slots := reserve ty.params}
  have stated (k) (hit : k ∈ (params ty).toList.map inputName) : Reserved init.slots.labels k :=
    reserve_contains unique (same ▸ hit)
  unfold arguments
  dsimp only
  rw [←Array.foldl_toList]
  exact kept_heads (params ty).toList init (same.symm ▸ unique) stated

end ViveProofs.Effects.Package.Allocation
