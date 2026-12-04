-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Describe

/-! An accumulator visit appends its own constraints and leaves
    the preceding items in their original order. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

def Adds (add : Rows → Option Rows) (items : List WordContract) := ∀ start, add start = some (start ++ items.toArray)

theorem Adds.empty : Adds some [] := by intro; simp

theorem Adds.then_ (x : Adds f xs) (y : Adds g ys) : Adds (fun s => f s >>= g) (xs ++ ys) := by
  intro start
  dsimp only
  rw [x]
  change g _ = _
  rw [y]
  simp [Array.append_assoc]

theorem Adds.fold {f : Rows → α → Option Rows} {vals : α → List WordContract} (xs : Array α)
    (each : ∀ x ∈ xs, Adds (fun start => f start x) (vals x)) :
    Adds (fun start => xs.foldlM f start) (xs.toList.flatMap vals) := by
  have one : ∀ x ∈ xs.toList, Adds (fun start => f start x) (vals x) := fun x m => each x (Array.mem_toList.mp m)
  simp only [←Array.foldlM_toList]
  generalize xs.toList = ys at one ⊢
  induction ys with
  | nil => exact Adds.empty
  | cons y ys ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp one
    exact head.then_ (ih rest)

theorem bound_adds : Adds (fun s => some (bound lo hi edge offset gs s)) (restrict edge offset gs lo hi) := by
  intro start
  simp only [bound,restrict, Bool.and_eq_true,beq_iff_eq]
  split
  · simp
  · rw [Array.push_eq_append_singleton]

private theorem insert_list (xs : List Nat) (start : Rows) (make : Nat → WordContract) :
    xs.foldl (fun acc i => acc.push (make i)) start = start ++ (xs.map make).toArray := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,Array.push_eq_append_singleton,Array.append_assoc]
    apply Array.toList_inj.mp
    simp

theorem pad_adds : Adds (fun s => some (pad a b edge off gs s)) (fill edge off gs a b) := by
  intro start
  simp only [pad,Id.run,Std.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind,bind_pure]
  unfold fill
  rw [insert_list]
  simp [Std.Range.size]

end ViveProofs.Surface.Layout.Contracts
