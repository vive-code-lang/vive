-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Transfers
import ViveProofs.Libraries.IndexedSort.Workers.Insertion

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

abbrev pivotBody := IndexedSort.pivotTail [0,1,2,3] 4 0

abbrev partitionAtBody := IndexedSort.partitionTail [0,1,2,3] [0,1,2] (pivot := 6) (low := 7) (pc := 0)

def partitionBody (pivot partitionAt : String) : List Instr :=
  [.step (.bin .sub 9 (.reg 5) (.lit 1)) 1 1,
   .step (.bin .sub 11 (.reg 5) (.reg 4)) 2 2,
   .step (.bin .shr 10 (.reg 11) (.lit 1)) 3 3,
   .step (.bin .add 10 (.reg 4) (.reg 10)) 4 4,
   .step (.call pivot [] [0, 1, 2, 3, 4, 10, 9, 8] []) 5 7,
   .step (.call partitionAt [] [0, 1, 2, 3, 4, 5, 8, 6, 7] []) 6 7,
   .ret true,
   .ret false]

/-- The insertion range uses slots 4 and 5. The
    probe flag alone gets a local snapshot. -/
def insertionBody (cmp credit exchange : String) : List Instr :=
  [.step (.set 15 (.reg 6)) 1 1,
   .step (.set 8 (.reg 4)) 2 2,
   .step (.set 9 (.lit 0)) 3 3,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 4 4,
   .step (.cmp .lt (.reg 8) (.reg 5)) 5 22,
   .step (.set 10 (.reg 8)) 6 6,
   .step (.cmp .lt (.reg 4) (.reg 10)) 7 3,
   .step (.bin .sub 11 (.reg 10) (.lit 1)) 8 8,
   .step (.call cmp [] [0, 1, 2, 3, 10, 11, 12] []) 9 26,
   .step (.cmp .eq (.reg 12) (.lit 0)) 10 20,
   .step (.drop 12) 11 11,
   .step (.cmp .eq (.reg 6) (.lit 0)) 17 12,
   .step (.bin .sub 13 (.reg 8) (.reg 4)) 13 13,
   .step (.clear 14) 14 14,
   .step (.call credit [] [13, 14] []) 15 26,
   .step (.cmp .lt (.reg 9) (.reg 14)) 16 24,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 17 17,
   .step (.call exchange [] [0, 1, 2, 10, 11] []) 18 26,
   .step (.set 10 (.reg 11)) 19 19,
   .jump 6,
   .step (.drop 12) 21 21,
   .jump 3,
   .step (.set 7 (.lit 1)) 23 23,
   .ret true,
   .step (.set 7 (.lit 0)) 25 25,
   .ret true,
   .ret false]

/-- The common subgraph in the rank and sorting implementations. All
    repeated calls must resolve to their designated worker. -/
structure Engine (p : Checked) where
  tuning : Tuning p
  compareAt : Target p
  swapAt : Target p
  pivot : Target p
  partitionAt : Target p
  partition : Target p
  insertion : Target p
  child : Child.Layout p compareAt.proc
  swap_ : Body swapAt.proc Exchange.code 2
  pivot_ : Body pivot.proc (pivotBody compareAt.name) 3
  partitionAt_ : Body partitionAt.proc (partitionAtBody swapAt.name compareAt.name) 6
  partition_ : Body partition.proc (partitionBody pivot.name partitionAt.name) 4
  insertion_ : Body insertion.proc (insertionBody compareAt.name tuning.credit.name swapAt.name) 8

private def readTuning [DecidableEq Instr] (p : Checked) (leaf credit : Target p) : Option (Tuning p) := do
  let scale ← target p credit.proc 1
  let leaf_ ← body? leaf.proc (leafBody scale.name) 3
  let credit_ ← body? credit.proc (creditBody scale.name) 5
  let scale_ ← body? scale.proc scaleCode 0
  return ⟨leaf,credit,scale,leaf_.down,credit_.down,scale_.down⟩

private def checkBodies [DecidableEq Instr] (tuning : Tuning p)
    (compareAt swapAt pivot partitionAt partition insertion : Target p) : Option (Engine p) := do
  let child ← Child.read p compareAt.proc
  let swap_ ← body? swapAt.proc Exchange.code 2
  let pivot_ ← body? pivot.proc (pivotBody compareAt.name) 3
  let partitionAt_ ← body? partitionAt.proc (partitionAtBody swapAt.name compareAt.name) 6
  let partition_ ← body? partition.proc (partitionBody pivot.name partitionAt.name) 4
  let insertion_ ← body? insertion.proc (insertionBody compareAt.name tuning.credit.name swapAt.name) 8
  return ⟨tuning,compareAt,swapAt,pivot,partitionAt,partition,insertion,child,swap_.down,
          pivot_.down,partitionAt_.down,partition_.down,insertion_.down⟩

def engine? [DecidableEq Instr] (p : Checked) (leaf insertion partition : Target p) : Option (Engine p) := do
  let pivot ← target p partition.proc 4
  let partitionAt ← target p partition.proc 5
  let compareAt ← target p insertion.proc 8
  let swapAt ← target p insertion.proc 17
  let credit ← target p insertion.proc 14
  let tuning ← readTuning p leaf credit
  checkBodies tuning compareAt swapAt pivot partitionAt partition insertion

abbrev Engine.Accepts (e : Engine p) (w : Window) := Callable p e.child.view_.cmp.proc w e.child.view_.fallible

variable {w : Window}

theorem Engine.Accepts.compare {e : Engine p} (accepts : e.Accepts w)
    (site : q.code[pc]? = some (.step (.call e.compareAt.name [] [0,1,2,3,x,y,d] []) yes no))
    (valid : w.Valid xs) (left : i < w.n) (right : j < w.n)
    (passed : ([0,1,2,3,x,y,d].map fun k => (packed n s)[k]!).toArray = w.cmpArgs xs i j none)
    (received : ∀ r : Option UInt64, ([0,1,2,3,x,y,d].map fun k =>
      (packed n (s.set d (r.map Value.word)))[k]!).toArray = w.cmpArgs xs i j r)
    (pass : ∀ r, Three w.order (w.read xs i) (w.read xs j) r → At p pol q n yes m (s.put d r) P)
    (fail : w.mayRefuse → At p pol q n no m (s.set d none) P) : At p pol q n pc m s P := by
  obtain ⟨fuel,r,ran,result⟩ := e.child.compares accepts pol m xs valid i j left right
  apply At.call e.compareAt site (fun s => s.set d (r.map Value.word)) ran passed
    (restore_set (received r))
  cases r with
  | none => exact fail result
  | some r => exact pass r result

theorem Engine.exchange (e : Engine p)
    (site : q.code[pc]? = some (.step (.call e.swapAt.name [] [0,1,2,x,y] []) yes no))
    (valid : w.Valid xs) (left : i < w.n) (right : j < w.n)
    (passed : ([0,1,2,x,y].map fun k => (packed n s)[k]!).toArray = w.swapArgs xs i j)
    (received : ∀ ys, ([0,1,2,x,y].map fun k => (packed n (s.set 0 (w.root ys)))[k]!).toArray = w.swapArgs ys i j)
    (pass : ∀ ys, w.Valid ys → w.read ys = swap (w.read xs) i j →
      At p pol q n yes m (s.set 0 (w.root ys)) P) : At p pol q n pc m s P := by
  obtain ⟨fuel,ys,ran,result,same⟩ := Exchange.worker e.swap_ pol m xs valid i j left right
  exact At.call e.swapAt site (fun s => s.set 0 (w.root ys)) ran passed
    (restore_set (received ys)) (pass ys result same)

theorem beginWorker (body : Body q code locals) (run_ : At p pol q n 0 m s P)
    (init : args.toList ++ List.replicate locals none = (List.range n).map s) :
    Produces p pol (Machine.frame q args) m P := by
  refine Produces.start body run_ ?_
  simpa [packed,← Array.toList_inj] using init

end ViveProofs.Libraries.Resident
