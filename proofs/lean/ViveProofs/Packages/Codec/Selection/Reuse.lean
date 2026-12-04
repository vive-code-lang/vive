-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Reads

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

private def inspect (p : Checked) (qs scan : List CheckedProc) : Result (Option Checked) := do
  for q in scan do
    unless ← q.allReachable do return none
  return some {p with procs := qs}

private theorem inspect_cons (p : Checked) (qs : List CheckedProc) (q : CheckedProc) (scan : List CheckedProc) :
    inspect p qs (q::scan) = (do if ← q.allReachable then inspect p qs scan else pure none) := by
  unfold inspect
  rw [List.forIn_cons]
  cases q.allReachable with
  | error => rfl
  | ok b => cases b <;> rfl

private theorem inspect_same (p : Checked) (qs scan : List CheckedProc) :
    inspect (graph p) (qs.map worker) (scan.map worker) = (inspect p qs scan).map (Option.map graph) := by
  induction scan with
  | nil => rfl
  | cons q scan ih =>
    rw [List.map_cons,inspect_cons,inspect_cons,show (worker q).allReachable = q.allReachable from rfl]
    cases q.allReachable with
    | error => rfl
    | ok b => cases b <;> first | rfl | exact ih

private def collect (p : Checked) (xs : List ProcInstance) (rev : List CheckedProc) : Result (Option Checked) := do
  let mut reversed := rev
  for inst in xs do
    if !inst.types.isEmpty then return none
    let proc ← p.procedure inst.name
    unless reusableBody p proc do return none
    reversed := proc :: reversed
  inspect p reversed.reverse reversed.reverse

private theorem collect_cons (p : Checked) (x : ProcInstance) (xs : List ProcInstance) (rev : List CheckedProc) :
    collect p (x::xs) rev = (do
      if !x.types.isEmpty then return none
      let proc ← p.procedure x.name
      if reusableBody p proc then collect p xs (proc::rev) else pure none) := by
  simp only [collect,List.forIn_cons]
  by_cases plain : !x.types.isEmpty
  · simp only [plain,↓reduceIte];rfl
  · simp only [if_neg plain]
    cases p.procedure x.name with
    | error => rfl
    | ok q =>
      simp only [bind,Except.bind,pure,Except.pure]
      cases reusableBody p q <;> rfl

private theorem collect_same (p : Checked) (xs : List ProcInstance) (rev : List CheckedProc) :
    collect (graph p) xs (rev.map worker) = (collect p xs rev).map (Option.map graph) := by
  induction xs generalizing rev with
  | nil =>
    change inspect _ _ _ = (inspect _ _ _).map _
    rw [←List.map_reverse,inspect_same]
  | cons x xs ih =>
    rw [collect_cons,collect_cons,pick]
    by_cases plain : !x.types.isEmpty
    · simp only [plain,↓reduceIte]; rfl
    · simp only [if_neg plain,then_map,reusable]
      cases p.procedure x.name with
      | error => rfl
      | ok q =>
        simp only [bind,Except.bind,pure,Except.pure]
        by_cases h : reusableBody p q <;> simp only [h,↓reduceIte,Bool.false_eq_true] <;> first | rfl | exact ih (q::rev)

theorem reuse (p : Checked) (xs : List ProcInstance) : sourceGraph? (graph p) xs = (sourceGraph? p xs).map (Option.map graph) :=
  collect_same p xs []

end ViveProofs.Packages.Codec.Select
