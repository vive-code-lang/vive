-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std
import Vive.Core.Result

/-! Package inventories enumerate successful lookups, retaining one copy
    of each type, symbol or grant. -/
namespace ViveProofs.Packages
open Vive.Core

theorem fromLast {motive : List γ → Prop} (nil : motive [])
    (append_singleton : ∀ rs r, motive rs → motive (rs ++ [r])) (xs) : motive xs := by
  have reverse (ys : List γ) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => rw [List.reverse_cons]; exact append_singleton _ _ ih
  simpa using reverse xs.reverse

theorem mem_eraseDups [BEq α] [LawfulBEq α] (r : α) (xs : List α) :
    r ∈ xs.eraseDups ↔ r ∈ xs := by
  have aux (xs acc : List α) : r ∈ List.eraseDups.loop xs acc ↔ r ∈ xs ∨ r ∈ acc := by
    induction xs generalizing acc with
    | nil => simp [List.eraseDups.loop]
    | cons x xs ih =>
      cases h : acc.elem x <;> simp only [List.eraseDups.loop, h, ih, List.mem_cons]
      · simp only [or_assoc, or_left_comm]
      · have hit : x ∈ acc := by simpa using h
        by_cases eq : r = x <;> simp [eq, hit]
  simpa [List.eraseDups] using aux xs []

theorem mapM_iff {f : α → Result β} {xs : List α} {ys : List β} (ran : xs.mapM f = .ok ys) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ran; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨v,first,rest⟩ := Result.bind_ok ran
    obtain ⟨vs,more,done⟩ := Result.bind_ok rest
    cases done
    simp [ih more,first,eq_comm,or_and_right,exists_or]

theorem mapM_exists {f : α → Result β} {xs : List α} :
    (∃ ys, xs.mapM f = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    rw [List.forall_mem_cons,←ih,List.mapM_cons]
    cases f x <;> cases xs.mapM f <;> simp [bind,Except.bind,pure,Except.pure]

theorem table_has [BEq α] [LawfulBEq α] [Hashable α] {rows : List (α × β)} {key : α} :
    (Std.HashMap.ofList rows)[key]?.isSome ↔ ∃ x, (key,x) ∈ rows := by
  rw [←Std.HashMap.contains_eq_isSome_getElem?,←Std.HashMap.mem_iff_contains,Std.HashMap.mem_ofList]
  simp

theorem table_iff [BEq α] [LawfulBEq α] [Hashable α] {rows : List (α × β)}
    (distinct : (rows.map Prod.fst).Nodup) : (Std.HashMap.ofList rows)[k]? = some v ↔ (k,v) ∈ rows := by
  have get (value) (m : (k,value) ∈ rows) : (Std.HashMap.ofList rows)[k]? = some value :=
    Std.HashMap.getElem?_ofList_of_mem (by simp) (by simpa [List.Nodup,List.pairwise_map] using distinct) m
  refine ⟨fun hit => ?_, get v⟩
  obtain ⟨w,has⟩ := table_has.mp (show (Std.HashMap.ofList rows)[k]?.isSome by rw [hit]; rfl)
  have eq := Option.some.inj ((get w has).symm.trans hit)
  exact eq ▸ has

theorem found_value {xs : List α} {accept : α → Bool} {f : α → β} (hit : a ∈ xs) (match_ : accept a)
    (same : ∀ x ∈ xs, accept x → f x = f a) : (xs.find? accept).map f = some (f a) := by
  cases got : xs.find? accept with
  | none => exact False.elim (List.find?_eq_none.mp got a hit match_)
  | some v => exact congrArg some (same v (List.mem_of_find?_eq_some got) (List.find?_some got))

end ViveProofs.Packages
