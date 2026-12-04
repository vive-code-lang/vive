-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BorrowedCallback.Reader
import Vive.Core.Reference.Library.Transfer.Visit
import Vive.Core.Reference.Provider.Boundary

/-! The selected callback executes to the predicted answer for every instantiation of the borrowed operands. The reference result retains the original receiver, extra arguments and memory. The checked instruction budget is independent of the slice length. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

abbrev Path (k : Kind) (p : Checked) (q : CheckedProc) (b : Bool) :=
  Adapter.Completion (Probe.env k (some b)) p (Adapter.entry (Probe.env k (some b)) q (Probe.invoke k)) 0
    (accepts k b) (Probe.response k b) 0

private def path? (k : Kind) (p : Checked) (q : CheckedProc) (b : Bool) : Option (Path k p q b) := do
  (←(Probe.reader p k (some b)).summarize? q (Probe.invoke k) 0).finish? (accepts k b) (Probe.response k b)

structure Handler (k : Kind) (p : Checked) (q : CheckedProc) where
  yes : Path k p q true
  no : Path k p q false

def handler? (k : Kind) (p : Checked) (q : CheckedProc) : Option (Handler k p q) := do
  return ⟨←path? k p q true,←path? k p q false⟩

def Handler.bound (b : Handler k p q) := max b.yes.cost.fixed b.no.cost.fixed

private theorem ran (s : Path k p q b) (x : Probe.Input k) (h : x.first.isSome = b) :
    let tag := returns x.bias k x.packet
    Returns p x.policy s.cost.fixed (Machine.frame q (args (receiver x.bias) k x.packet)) x.mem
      tag.isSome (args (receiver x.bias) k x.packet tag) x.mem := by
  let sample : Probe.Sample k (some b) := ⟨x,fun _ eq => h.trans (Option.some.inj eq)⟩
  have issued := s.runs sample
  rw [Adapter.entry,Probe.start,Probe.returned] at issued
  have eq : (returns x.bias k x.packet).isSome = accepts k b := Probe.status sample
  dsimp only
  rw [eq]
  exact issued

theorem Handler.runs (s : Handler k p q) (packet : Packet k) (enough : s.bound ≤ n) :
    let tag := returns bias k packet
    Returns p policy n (Machine.frame q (args (receiver bias) k packet)) mem tag.isSome
      (args (receiver bias) k packet tag) mem := by
  let x : Probe.Input k := ⟨bias,packet,0,mem,policy⟩
  cases h : x.first.isSome
  · exact (ran s.no x h).extend (Nat.le_trans (Nat.le_max_right ..) enough)
  · exact (ran s.yes x h).extend (Nat.le_trans (Nat.le_max_left ..) enough)

def inspect (k : Kind) (out : Machine.Stop) : Result (Value × Option UInt64) := do
  match out with
  | .fault why => .error why
  | .returned tag vals =>
    let self ← liveAt vals 0
    if tag then return (self,some (← readArg vals (.reg (position k))))
    return (self,none)

def call (p : Checked) (policy : RunPolicy) (q : CheckedProc) (n : Nat) (self : Value)
    (k : Kind) (packet : Packet k) (mem : Memory) : Result (Value × Option UInt64 × Memory) := do
  let (reply,after_) ← Machine.exec p policy n (Machine.frame q (args self k packet)) [] mem
  let (state,out) ← inspect k reply
  return (state,out,after_)

private theorem decoded {result_ : Option UInt64} (same : Prefix (args self k packet result_) vals) :
    inspect k (.returned result_.isSome vals) = .ok (self,result_) := by
  have ctx : vals[0]! = some self := by cases k <;> exact same.read 0 (by simp [args])
  have value : vals[position k]! = word result_ := by cases k <;> exact same.read (position _) (by simp [position,args])
  rw [CallInventory.value_eq_join] at ctx value
  cases result_ <;> simp only [inspect,liveAt,readArg,ctx,value,word,Option.isSome,Option.map,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]

theorem Handler.call (s : Handler k p q) (enough : s.bound ≤ n) (packet : Packet k) :
    BorrowedCallback.call p policy q n (receiver bias) k packet mem = .ok (receiver bias,returns bias k packet,mem) := by
  obtain ⟨out,exec,seen⟩ := s.runs (bias := bias) (mem := mem) (policy := policy) packet enough
  simp [BorrowedCallback.call,exec,decoded seen,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Library.BorrowedCallback
