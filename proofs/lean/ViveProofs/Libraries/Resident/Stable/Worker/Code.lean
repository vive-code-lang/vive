-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.InPlace.Worker
import ViveProofs.Libraries.Resident.Stable.RunEnd.Worker
import ViveProofs.Libraries.Resident.Stable.RunIndices.Worker
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Worker
import ViveProofs.Libraries.Resident.Stable.Apply.Contract

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

def code (run indices merge plan apply_ reverse_ splice inPlace : String) : List Instr :=
  [.step (.set 13 (.lit 0)) 1 1,
   .step (.set 12 (.reg 2)) 2 2,
   .step (.openSlice 4 0 (.reg 1) (.reg 2)) 3 39,
   .step (.call run [] [4, 3, 13, 12, 5, 7] []) 4 38,
   .step (.cmp .eq (.reg 5) (.reg 12)) 5 9,
   .step (.drop 4) 6 6,
   .step (.cmp .eq (.reg 7) (.lit 0)) 8 7,
   .step (.reverseRange 0 (.reg 1) (.reg 2)) 8 39,
   .ret true,
   .step (.call run [] [4, 3, 5, 12, 6, 8] []) 10 38,
   .step (.cmp .lt (.lit 16) (.reg 12)) 11 28,
   .step (.alloc 9 (.reg 12)) 12 28,
   .step (.alloc 10 (.reg 12)) 13 27,
   .step (.cmp .eq (.reg 6) (.reg 12)) 14 21,
   .step (.call indices [] [9, 13, 5, 7] []) 15 40,
   .step (.call indices [] [9, 5, 12, 8] []) 16 40,
   .step (.call merge [] [4, 3, 9, 10, 13, 5, 12] []) 17 40,
   .step (.move 9 11) 18 18,
   .step (.move 10 9) 19 19,
   .step (.move 11 10) 20 20,
   .jump 22,
   .step (.call plan [] [4, 3, 9, 10, 12] []) 22 40,
   .step (.drop 10) 23 23,
   .step (.drop 4) 24 24,
   .step (.call apply_ [] [0, 1, 2, 9, 12] []) 25 44,
   .step (.drop 9) 26 26,
   .ret true,
   .step (.drop 9) 28 28,
   .step (.drop 4) 29 29,
   .step (.cmp .eq (.reg 6) (.reg 12)) 30 36,
   .step (.cmp .eq (.reg 7) (.lit 0)) 32 31,
   .step (.call reverse_ [] [0, 1, 2, 13, 5] []) 32 39,
   .step (.cmp .eq (.reg 8) (.lit 0)) 34 33,
   .step (.call reverse_ [] [0, 1, 2, 5, 12] []) 34 39,
   .step (.call splice [] [0, 1, 2, 3, 13, 5, 12] []) 35 39,
   .ret true,
   .step (.call inPlace [] [0, 1, 2, 3, 12] []) 37 39,
   .ret true,
   .step (.drop 4) 39 39,
   .ret false,
   .step (.drop 9) 41 41,
   .step (.drop 10) 42 42,
   .step (.drop 4) 43 43,
   .ret false,
   .step (.drop 9) 45 45,
   .ret false]

structure TwoRuns (p : Checked) where
  run : Target p
  indices : Target p
  merge : Target p
  scan : RunEnd.Layout p run.proc
  populate : RunIndices.Layout indices.proc
  combine : Merge.Layout p merge.proc

private def twoRuns? (p : Checked) (q : CheckedProc) : Option (TwoRuns p) := do
  let run ← target p q 3
  let indices ← target p q 14
  let merge ← target p q 16
  return ⟨run,indices,merge,← RunEnd.inspect p run.proc,(← body? indices.proc RunIndices.code 3).down,
    ← Merge.inspect p merge.proc⟩

structure Planner (p : Checked) where
  plan : Target p
  apply_ : Target p
  planner : IndexPlan.Layout p plan.proc
  install : Apply.Certificate p apply_.proc

private def planner? (p : Checked) (q : CheckedProc) : Option (Planner p) := do
  let plan ← target p q 21
  let apply_ ← target p q 24
  return ⟨plan,apply_,← IndexPlan.inspect p plan.proc,← Apply.inspect p apply_.proc⟩

structure LocalMerge (p : Checked) where
  rev : Target p
  splice : Target p
  fallback : Target p
  reverse_ : Reverse.Layout p rev.proc
  joining : Splice.Layout p splice
  bottomUp : InPlace.Layout p fallback.proc

private def localMerge? (p : Checked) (q : CheckedProc) : Option (LocalMerge p) := do
  let rev ← target p q 31
  let splice ← target p q 34
  let fallback ← target p q 36
  return ⟨rev,splice,fallback,← Reverse.inspect p rev.proc,← Splice.inspect p splice,
    ← InPlace.inspect p fallback.proc⟩

structure Layout (p : Checked) (q : CheckedProc) extends TwoRuns p, Planner p, LocalMerge p where
  body : Body q (code run.name indices.name merge.name plan.name apply_.name rev.name splice.name fallback.name) 10

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← twoRuns? p q
  let b ← planner? p q
  let c ← localMerge? p q
  let body ← body? q (code a.run.name a.indices.name a.merge.name b.plan.name b.apply_.name c.rev.name
    c.splice.name c.fallback.name) 10
  return ⟨a,b,c,body.down⟩

structure Comparisons (g : Layout p q) (w : Window) : Prop where
  scan : Compares Window.sharedArgs p g.scan.cmp.proc w
  combine : Compares Window.sharedArgs p g.combine.cmp.proc w
  planner : Compares Window.sharedArgs p g.planner.merge.cmp.proc w
  joining : Splice.Comparisons g.joining w
  bottomUp : Splice.Comparisons g.bottomUp.splice w
end Sorting

end ViveProofs.Libraries.Resident.Stable
