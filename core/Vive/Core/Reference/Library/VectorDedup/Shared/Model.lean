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

def Calls.prefixCode (h : Calls p) : List Instr :=
  [.jump 3,.step (.len 2 0) 2 2,.ret true,
   .step (.borrowCell 3 0 (.lit 0)) 4 1,.step (.set 6 (.lit 1)) 5 5,.jump 8,
   .step (.drop 3) 7 7,.jump 1,
   .step (.borrowCell 4 0 (.reg 6)) 9 6,
   .step (.call h.compare.name [] [1,4,3,5] []) 13 (edge h.mayReject 13 10),
   .step (.drop 4) 11 11,.step (.drop 3) 12 12,.ret false,
   .step (.drop 3) 14 14,.step (.cmp .eq (.reg 5) (.lit 0)) 17 15,
   .step (.drop 4) 16 16,.jump 34,.step (.drop 5) 18 18,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 19 19,.jump 22,
   .step (.drop 4) 21 21,.jump 1,
   .step (.borrowCell 3 0 (.reg 6)) 23 20,
   .step (.call h.compare.name [] [1,3,4,5] []) 27 (edge h.mayReject 27 24),
   .step (.drop 3) 25 25,.step (.drop 4) 26 26,.ret false,
   .step (.drop 4) 28 28,.step (.cmp .eq (.reg 5) (.lit 0)) 31 29,
   .step (.drop 3) 30 30,.jump 34,.step (.drop 5) 32 32,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 33 33,.jump 5,
   .step (.bin .sub 2 (.reg 6) (.lit 1)) 35 35,.ret true]

def Calls.code (h : Calls p) (seek finish_ : String) : List Instr :=
  [.step (.borrow 6 0 {}) 1 1,.step (.call seek [] [6,1,7] []) 49 50,
   .step (.len 8 0) 3 3,.step (.cmp .lt (.reg 7) (.reg 8)) 4 48,
   .step (.compactOpen 3 0 (.reg 7)) 5 8,.step (.compactNext 3 4) 6 47,.jump 9,
   .step (.call finish_ [] [3,0] []) 8 8,.ret false,.step (.compactNext 3 5) 10 46,.jump 37,
   .step (.compactNext 3 5) 12 46,.jump 16,
   .step (.compactKeep 3 4) 14 13,.step (.compactKeep 3 5) 15 14,.jump 7,
   .step (.borrow 9 5 {}) 17 17,.step (.borrow 10 4 {}) 18 18,
   .step (.call h.compare.name [] [1,9,10,2] []) 51 (edge h.mayReject 51 52),
   .step (.cmp .eq (.reg 2) (.lit 0)) 20 21,.jump 42,.step (.drop 2) 22 22,.jump 25,
   .step (.compactKeep 3 4) 24 23,.jump 7,
   .step (.call h.dispose.name [] [1,5] []) 26 (edge h.mayRefuse 26 23),
   .step (.compactNext 3 5) 27 46,.jump 31,
   .step (.compactKeep 3 4) 29 28,.step (.compactKeep 3 5) 30 29,.jump 7,
   .step (.borrow 11 5 {}) 32 32,.step (.borrow 12 4 {}) 33 33,
   .step (.call h.compare.name [] [1,11,12,2] []) 53 (edge h.mayReject 53 54),
   .step (.cmp .eq (.reg 2) (.lit 0)) 35 36,.jump 42,.step (.drop 2) 37 37,.jump 40,
   .step (.compactKeep 3 4) 39 38,.jump 7,
   .step (.call h.dispose.name [] [1,5] []) 41 (edge h.mayRefuse 41 38),
   .jump 11,.step (.drop 2) 43 43,.step (.compactKeep 3 4) 44 43,
   .step (.move 5 4) 45 45,.jump 11,.step (.compactKeep 3 4) 47 46,
   .step (.call finish_ [] [3,0] []) 48 48,.ret true,
   .step (.endLoans [6]) 2 2,.step (.endLoans [6]) 8 8,
   .step (.endLoans [9,10]) 19 19,.step (.endLoans [9,10]) 13 13,
   .step (.endLoans [11,12]) 34 34,.step (.endLoans [11,12]) 28 28]

structure Certificate (p : Checked) (q : CheckedProc) where
  h : Calls p
  seek : Adjacent.Selected p
  finish_ : FinishWorker p
  body : Body q (h.code seek.name finish_.name) 11
  scan : Body seek.proc h.prefixCode 4

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let seek ← Worker.find? p q 1 (fun _ => some ())
  let finish_ ← Worker.find? p q 47 Compaction.Finish.certify?
  let cmp ← Worker.find? p q 18 (fun _ => some ())
  let dispose ← Worker.find? p q 25 (fun _ => some ())
  let h : Calls p := ⟨cmp,dispose,routed q 18,routed q 25⟩
  let body ← body? q (h.code seek.name finish_.name) 11
  let scan ← body? seek.proc h.prefixCode 4
  return ⟨h,seek,finish_,body.down,scan.down⟩

end Vive.Core.Reference.Library.VectorDedup.Shared
