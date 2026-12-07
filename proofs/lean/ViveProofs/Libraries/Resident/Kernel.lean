-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Transfers
import ViveProofs.Libraries.IndexedSort.Workers.Insertion

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

def pivotBody (cmp : String) : List Instr :=
  [.step (.set 11 (.reg 4)) 1 1,
   .step (.set 12 (.reg 5)) 2 2,
   .step (.set 13 (.reg 6)) 3 3,
   .step (.call cmp [] [0, 1, 2, 3, 11, 12, 8] []) 4 19,
   .step (.cmp .eq (.reg 8) (.lit 2)) 8 5,
   .step (.set 9 (.reg 11)) 6 6,
   .step (.set 10 (.reg 12)) 7 7,
   .jump 10,
   .step (.set 9 (.reg 12)) 9 9,
   .step (.set 10 (.reg 11)) 10 10,
   .step (.drop 8) 11 11,
   .step (.call cmp [] [0, 1, 2, 3, 10, 13, 8] []) 12 19,
   .step (.cmp .eq (.reg 8) (.lit 2)) 15 13,
   .step (.set 7 (.reg 10)) 14 14,
   .ret true,
   .step (.drop 8) 16 16,
   .step (.call cmp [] [0, 1, 2, 3, 9, 13, 8] []) 17 19,
   .step (.select .eq 7 (.reg 8) (.lit 2) (.reg 9) (.reg 13)) 18 18,
   .ret true,
   .ret false]

def partitionAtBody (exchange cmp : String) : List Instr :=
  [.step (.set 15 (.reg 4)) 1 1,
   .step (.set 16 (.reg 5)) 2 2,
   .step (.set 17 (.reg 6)) 3 3,
   .step (.bin .sub 9 (.reg 5) (.lit 1)) 4 4,
   .step (.call exchange [] [0, 1, 2, 17, 9] []) 5 36,
   .step (.set 10 (.reg 4)) 6 6,
   .step (.set 11 (.reg 4)) 7 7,
   .step (.cmp .lt (.reg 11) (.reg 9)) 8 31,
   .step (.call cmp [] [0, 1, 2, 3, 11, 9, 12] []) 9 36,
   .step (.cmp .eq (.reg 12) (.lit 1)) 16 10,
   .step (.call exchange [] [0, 1, 2, 10, 11] []) 11 36,
   .step (.select .eq 13 (.reg 12) (.lit 0) (.lit 1) (.lit 0)) 12 12,
   .step (.drop 12) 13 13,
   .step (.bin .add 10 (.reg 10) (.reg 13)) 14 14,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 15 15,
   .jump 7,
   .step (.drop 12) 17 17,
   .step (.call exchange [] [0, 1, 2, 10, 11] []) 18 36,
   .step (.bin .add 14 (.reg 10) (.lit 1)) 19 19,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 20 20,
   .step (.cmp .lt (.reg 11) (.reg 9)) 21 32,
   .step (.call cmp [] [0, 1, 2, 3, 11, 9, 12] []) 22 36,
   .step (.cmp .eq (.reg 12) (.lit 2)) 28 23,
   .step (.call exchange [] [0, 1, 2, 14, 11] []) 24 36,
   .step (.cmp .eq (.reg 12) (.lit 1)) 27 25,
   .step (.call exchange [] [0, 1, 2, 10, 14] []) 26 36,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 27 27,
   .step (.bin .add 14 (.reg 14) (.lit 1)) 28 28,
   .step (.drop 12) 29 29,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 30 30,
   .jump 20,
   .step (.set 14 (.reg 10)) 32 32,
   .step (.call exchange [] [0, 1, 2, 14, 9] []) 33 36,
   .step (.set 7 (.reg 10)) 34 34,
   .step (.bin .add 8 (.reg 14) (.lit 1)) 35 35,
   .ret true,
   .ret false]

def partitionBody (pivot partitionAt : String) : List Instr :=
  [.step (.set 12 (.reg 4)) 1 1,
   .step (.set 13 (.reg 5)) 2 2,
   .step (.bin .sub 9 (.reg 5) (.lit 1)) 3 3,
   .step (.bin .sub 11 (.reg 5) (.reg 4)) 4 4,
   .step (.bin .shr 10 (.reg 11) (.lit 1)) 5 5,
   .step (.bin .add 10 (.reg 4) (.reg 10)) 6 6,
   .step (.call pivot [] [0, 1, 2, 3, 12, 10, 9, 8] []) 7 9,
   .step (.call partitionAt [] [0, 1, 2, 3, 12, 13, 8, 6, 7] []) 8 9,
   .ret true,
   .ret false]

def insertionBody (cmp credit exchange : String) : List Instr :=
  [.step (.set 16 (.reg 4)) 1 1,
   .step (.set 17 (.reg 5)) 2 2,
   .step (.set 18 (.reg 6)) 3 3,
   .step (.set 8 (.reg 4)) 4 4,
   .step (.set 9 (.lit 0)) 5 5,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 6 6,
   .step (.cmp .lt (.reg 8) (.reg 5)) 7 26,
   .step (.set 10 (.reg 8)) 8 8,
   .step (.cmp .lt (.reg 4) (.reg 10)) 9 5,
   .step (.bin .sub 11 (.reg 10) (.lit 1)) 10 10,
   .step (.call cmp [] [0, 1, 2, 3, 10, 11, 12] []) 11 30,
   .step (.cmp .eq (.reg 12) (.lit 0)) 12 24,
   .step (.drop 12) 13 13,
   .step (.cmp .eq (.reg 6) (.lit 0)) 21 14,
   .step (.bin .sub 13 (.reg 8) (.reg 4)) 15 15,
   .step (.call credit [] [13, 15] []) 16 30,
   .step (.set 14 (.reg 15)) 17 17,
   .step (.clear 15) 18 18,
   .step (.cmp .lt (.reg 9) (.reg 14)) 19 28,
   .step (.drop 14) 20 20,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 21 21,
   .step (.call exchange [] [0, 1, 2, 10, 11] []) 22 30,
   .step (.set 10 (.reg 11)) 23 23,
   .jump 8,
   .step (.drop 12) 25 25,
   .jump 5,
   .step (.set 7 (.lit 1)) 27 27,
   .ret true,
   .step (.set 7 (.lit 0)) 29 29,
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
  pivot_ : Body pivot.proc (pivotBody compareAt.name) 6
  partitionAt_ : Body partitionAt.proc (partitionAtBody swapAt.name compareAt.name) 9
  partition_ : Body partition.proc (partitionBody pivot.name partitionAt.name) 6
  insertion_ : Body insertion.proc (insertionBody compareAt.name tuning.credit.name swapAt.name) 11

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
  let pivot_ ← body? pivot.proc (pivotBody compareAt.name) 6
  let partitionAt_ ← body? partitionAt.proc (partitionAtBody swapAt.name compareAt.name) 9
  let partition_ ← body? partition.proc (partitionBody pivot.name partitionAt.name) 6
  let insertion_ ← body? insertion.proc (insertionBody compareAt.name tuning.credit.name swapAt.name) 11
  return ⟨tuning,compareAt,swapAt,pivot,partitionAt,partition,insertion,child,swap_.down,
          pivot_.down,partitionAt_.down,partition_.down,insertion_.down⟩

def engine? [DecidableEq Instr] (p : Checked) (leaf insertion partition : Target p) : Option (Engine p) := do
  let pivot ← target p partition.proc 6
  let partitionAt ← target p partition.proc 7
  let compareAt ← target p insertion.proc 10
  let swapAt ← target p insertion.proc 21
  let credit ← target p insertion.proc 15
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
  apply At.call e.compareAt site (fun s => s.set d (r.map Value.word)) ran passed (by exact Nat.le_refl 7)
    (restore_set (by simp) (received r))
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
  exact At.call e.swapAt site (fun s => s.set 0 (w.root ys)) ran passed (by exact Nat.le_refl 5)
    (restore_set (by simp) (received ys)) (pass ys result same)

theorem beginWorker (body : Body q code locals) (run_ : At p pol q n 0 m s P)
    (init : args.toList ++ List.replicate locals none = (List.range n).map s) :
    Produces p pol (Machine.frame q args) m P := by
  refine Produces.start body run_ ?_
  simpa [packed,← Array.toList_inj] using init

end ViveProofs.Libraries.Resident
