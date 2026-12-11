-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Reads

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

private theorem reach_same (qs : List CheckedProc) :
    (qs.map worker).allM CheckedProc.allReachable = qs.allM CheckedProc.allReachable := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.allM,show (worker q).allReachable = q.allReachable from rfl,ih]

private theorem bodies_same (p : Checked) (xs : List ProcInstance) (rev : List CheckedProc) :
    sourceBodies (graph p).procedure (reusableBody (graph p)) xs (rev.map worker) =
      (sourceBodies p.procedure (reusableBody p) xs rev).map (Option.map (List.map worker)) := by
  induction xs generalizing rev with
  | nil => simp [sourceBodies,List.map_reverse,Except.map]
  | cons x xs ih =>
    simp only [sourceBodies,pick]
    split
    · rfl
    cases p.procedure x.name with
    | error => rfl
    | ok q =>
      simp only [Except.map,bind,Except.bind,reusable]
      split
      · exact ih (q::rev)
      · rfl

theorem reuse (p : Checked) (xs : List ProcInstance) :
    sourceGraph? (graph p) xs = (sourceGraph? p xs).map (Option.map graph) := by
  unfold sourceGraph? sourceGraphWith
  dsimp only
  have selected := bodies_same p xs []
  simp only [List.map_nil] at selected
  rw [selected]
  cases sourceBodies p.procedure (reusableBody p) xs [] with
  | error => rfl
  | ok opt =>
    cases opt with
    | none => rfl
    | some qs =>
      simp only [Except.map,Option.map,bind,Except.bind,reach_same]
      cases qs.allM CheckedProc.allReachable with
      | error => rfl
      | ok b => cases b <;> rfl

end ViveProofs.Packages.Codec.Select
