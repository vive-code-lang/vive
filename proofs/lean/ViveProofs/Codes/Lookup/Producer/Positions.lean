-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveCodeLookup

/-! The numeric table contains the initial position zero and
    the position following every element of the list. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Packing (positions)

private def scan (next : Nat → α → Nat) (cur : Nat) : List α → List Nat
  | [] => [cur]
  | x::xs => cur :: scan next (next cur x) xs

private theorem accum (xs : List α) (prev : Array Nat) (cur : Nat) (step : Nat → α → Nat) :
    (xs.foldl (fun (a : Array Nat) x => a.push (step a.back! x)) (prev.push cur)).toList =
    prev.toList ++ scan step cur xs := by
  induction xs generalizing prev cur with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [scan,Array.back!,getElem!_def]

private theorem layout (xs : List α) (step : Nat → α → Nat) :
    (positions step xs).toList = scan step 0 xs := by simpa [positions] using accum xs #[] 0 step

private theorem count_scan (xs : List α) (step : Nat → α → Nat) (v : Nat) :
    (scan step v xs).length = xs.length+1 := by induction xs generalizing v <;> simp [scan, *]

theorem positions_size (xs : List α) (step : Nat → α → Nat) : (positions step xs).size = xs.length+1 := by
  rw [←Array.length_toList,layout,count_scan]

private theorem at_scan (xs : List α) (step : Nat → α → Nat) (v i : Nat) (fit : i ≤ xs.length) :
    (scan step v xs)[i]? = some ((xs.take i).foldl step v) := by
  induction xs generalizing v i with
  | nil => simp at fit; subst i; rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (step v x) i (by simpa using fit)

theorem position_at (xs : List α) (step : Nat → α → Nat) (fit : i ≤ xs.length) :
    (positions step xs)[i]? = some ((xs.take i).foldl step 0) := by
  rw [←Array.getElem?_toList,layout,at_scan _ _ _ _ fit]

end ViveProofs.Codes.Lookup.Producer
