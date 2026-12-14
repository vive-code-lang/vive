-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Adjacent.Model
import Vive.Core.Reference.Library.VectorDedup.Residents

/-! Each comparison borrows two residents. One policy receives both loans and takes every matching duplicate. -/
namespace Vive.Core.Reference.Library.VectorDedup.Shared
open Machine
open Adjacent (edge routed resumeEdge)

structure State where
  policy : Value
  memory : Memory

structure Calls (p : Checked) where
  compare : Adjacent.Selected p
  dispose : Adjacent.Selected p
  mayReject : Bool
  mayRefuse : Bool

def loans (a : State) (later earlier : Value) (flag : Option UInt64 := none) : Slots :=
  #[some a.policy,some (.reference later),some (.reference earlier),flag.map Value.word]

def Calls.compared (h : Calls p) (pol : RunPolicy) (a : State) (later earlier : Value)
    (b : State) (flag : Option UInt64) (ticks : Nat) :=
  (flag.isSome = false → h.mayReject = true) ∧
  Returns p pol ticks (frame h.compare.proc (loans a later earlier))
    a.memory flag.isSome (loans b later earlier flag) b.memory

def Calls.disposed (h : Calls p) (pol : RunPolicy) (a : State) (later : Value)
    (ok : Bool) (b : State) (ticks : Nat) :=
  (ok = false → h.mayRefuse = true) ∧
  Returns p pol ticks (frame h.dispose.proc #[some a.policy,some later])
    a.memory ok #[some b.policy,none] b.memory

inductive Walk (h : Calls p) (pol : RunPolicy) :
    List Value → State → Bool → List Value → State → Nat → Prop
  | empty : Walk h pol [] a true [] a 0
  | last : Walk h pol [x] a true [x] a 0
  | rejected (r : h.compared pol a y x b none n) :
      Walk h pol (x::y::xs) a false (x::y::xs) b n
  | distinct (r : h.compared pol a y x b (some 0) n)
      (rest : Walk h pol (y::xs) b ok ys c k) :
      Walk h pol (x::y::xs) a ok (x::ys) c (n+k)
  | consumed (r : h.compared pol a y x b (some v) n) (same : v ≠ 0)
      (dispose : h.disposed pol b y true d m) (rest : Walk h pol (x::xs) d ok ys c k) :
      Walk h pol (x::y::xs) a ok ys c (n+m+k)
  | interrupted (r : h.compared pol a y x b (some v) n) (same : v ≠ 0)
      (dispose : h.disposed pol b y false d m) :
      Walk h pol (x::y::xs) a false (x::xs) d (n+m)

def slots (cap : Nat) (xs : List Value) (s : State) : Slots :=
  #[some (.buffer cap xs.toArray),some s.policy]

private def Calls.prefixStep (h : Calls p) (pc miss later earlier : Nat) : List Instr :=
  [.step (.borrowCell later 0 (.reg 6)) (pc+1) miss,
   .step (.call h.compare.name [] [1,later,earlier,5] []) (pc+5) (edge h.mayReject (pc+5) (pc+2)),
   .step (.drop later) (pc+3) (pc+3),.step (.drop earlier) (pc+4) (pc+4),.ret false,
   .step (.drop earlier) (pc+6) (pc+6),.step (.cmp .eq (.reg 5) (.lit 0)) (pc+9) (pc+7),
   .step (.drop later) (pc+8) (pc+8),.jump 25,.step (.drop 5) (pc+10) (pc+10),
   .step (.bin .add 6 (.reg 6) (.lit 1)) (pc+11) (pc+11)]

def Calls.prefixCode (h : Calls p) : List Instr :=
  [.step (.borrowCell 3 0 (.lit 0)) 1 27,.step (.set 6 (.lit 1)) 2 2] ++
  h.prefixStep 2 29 4 3 ++ h.prefixStep 13 31 3 4 ++
  [.jump 2,.step (.bin .sub 2 (.reg 6) (.lit 1)) 26 26,.ret true,
   .step (.len 2 0) 28 28,.ret true,.step (.drop 3) 30 30,.jump 27,.step (.drop 4) 32 32,.jump 27]

private def Calls.compactStep (h : Calls p) (pc loan end_ refused : Nat) : List Instr :=
  [.step (.compactNext 3 5) (pc+1) 29,
   .step (.borrow loan 5 {}) (pc+2) (pc+2),.step (.borrow (loan+1) 4 {}) (pc+3) (pc+3),
   .step (.call h.compare.name [] [1,loan,loan+1,2] []) end_ (edge h.mayReject end_ (end_+1)),
   .step (.cmp .eq (.reg 2) (.lit 0)) (pc+5) (pc+6),.jump 25,.step (.drop 2) (pc+7) (pc+7),
   .step (.call h.dispose.name [] [1,5] []) (pc+8) (edge h.mayRefuse (pc+8) refused)]

def Calls.code (h : Calls p) (seek finish_ : String) : List Instr :=
  [.step (.borrow 6 0 {}) 1 1,.step (.call seek [] [6,1,7] []) 44 45,
   .step (.len 8 0) 3 3,.step (.cmp .lt (.reg 7) (.reg 8)) 4 31,
   .step (.compactOpen 3 0 (.reg 7)) 5 33,.step (.compactNext 3 4) 6 30,
   .step (.compactNext 3 5) 7 29,.jump 23] ++
  h.compactStep 8 9 46 37 ++ h.compactStep 16 11 48 42 ++
  [.jump 8,.step (.drop 2) 26 26,.step (.compactKeep 3 4) 27 26,
   .step (.move 5 4) 28 28,.jump 8,.step (.compactKeep 3 4) 30 29,
   .step (.call finish_ [] [3,0] []) 31 31,.ret true,
   .step (.call finish_ [] [3,0] []) 33 33,.ret false,
   .step (.compactKeep 3 4) 35 34,.step (.compactKeep 3 5) 36 35,.jump 32,.step (.compactKeep 3 4) 38 37,.jump 32,
   .step (.compactKeep 3 4) 40 39,.step (.compactKeep 3 5) 41 40,.jump 32,.step (.compactKeep 3 4) 43 42,.jump 32,
   .step (.endLoans [6]) 2 2,.step (.endLoans [6]) 33 33,
   .step (.endLoans [9,10]) 12 12,.step (.endLoans [9,10]) 34 34,
   .step (.endLoans [11,12]) 20 20,.step (.endLoans [11,12]) 39 39]

structure Certificate (p : Checked) (q : CheckedProc) where
  h : Calls p
  seek : Adjacent.Selected p
  finish_ : FinishWorker p
  body : Body q (h.code seek.name finish_.name) 11
  scan : Body seek.proc h.prefixCode 4

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let seek ← Worker.find? p q 1 (fun _ => some ())
  let finish_ ← Worker.find? p q 30 Compaction.Finish.certify?
  let cmp ← Worker.find? p q 11 (fun _ => some ())
  let dispose ← Worker.find? p q 15 (fun _ => some ())
  let h : Calls p := ⟨cmp,dispose,routed q 11,routed q 15⟩
  let body ← body? q (h.code seek.name finish_.name) 11
  let scan ← body? seek.proc h.prefixCode 4
  return ⟨h,seek,finish_,body.down,scan.down⟩

end Vive.Core.Reference.Library.VectorDedup.Shared
