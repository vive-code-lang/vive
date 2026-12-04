-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BorrowedCallback.Handler

/-! Every finite synchronous provider can choose the next callback and the final result from the previous status and visible word. The handler preserves the borrowed receiver and the original memory. The driver observes its previous output cell on a refusal. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

abbrev Word := Option UInt64

inductive Script (k : Kind)
  | done (result : Word)
  | ask (packet : Packet k) (previous : Word) (next : Bool → Word → Script k)

def visible (old : Word) : Word → Word | none => old | some n => some n

structure Turn (k : Kind) where
  data : Packet k
  previous : Word
  reply : Word

structure Journal (k : Kind) where
  turns : List (Turn k)
  result : Word

def Journal.add (e : Turn k) (j : Journal k) := {j with turns := e :: j.turns}

def Script.journal (bias : UInt64) : Script k → Journal k
  | .done r => ⟨[],r⟩
  | .ask data old next =>
    let r := returns bias k data
    ((next r.isSome (visible old r)).journal bias).add ⟨data,old,r⟩

def Script.run (p : Checked) (policy : RunPolicy) (q : CheckedProc) (fuel : Nat) :
    Value → Memory → Script k → Result (Value × Memory × Journal k)
  | self,m,.done r => .ok (self,m,⟨[],r⟩)
  | self,m,.ask data old next => do
    let (state,r,mem) ← call p policy q fuel self k data m
    let (last,after_,j) ← (next r.isSome (visible old r)).run p policy q fuel state mem
    return (last,after_,j.add ⟨data,old,r⟩)

variable (h : Handler k p q) (enough : h.bound ≤ fuel)
include h enough in
theorem Handler.journal (d : Script k) :
    d.run p policy q fuel (receiver bias) m = .ok (receiver bias,m,d.journal bias) := by
  induction d with
  | done _ => rfl
  | ask x old next ih =>
    simp [Script.run,h.call enough,ih,Script.journal,bind,Except.bind,pure,Except.pure]

def once (packet : Packet k) : Script k := .ask packet none fun ok v => .done (if ok then v else none)

theorem one (packet : Packet k) (bias : UInt64) :
    (once packet).journal bias = ⟨[⟨packet,none,returns bias k packet⟩],returns bias k packet⟩ := by
  simp only [once,Script.journal]
  cases returns bias k packet <;> rfl

end Vive.Core.Reference.Library.BorrowedCallback
