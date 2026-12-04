-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BorrowedCallback.Binding

/-! Bind the driver and its concrete handler at the checked client’s own call site. Each successful or refusing dialogue has exactly the predicted provider transcript, preserves the incoming arguments and memory, and returns the provider’s final optional word. -/
namespace Vive.Core.Reference.Library.BorrowedCallback

abbrev Root (k : Kind) (p : Checked) (q : CheckedProc) :=
  Transfer.Exchange (Probe.env k none) p q (symbol k) (Probe.initial k) (Probe.request false) (Probe.request ·) id (Probe.initial k ·)

structure Plan (k : Kind) (src : Program) (p : Checked) (q : CheckedProc) where
  root : Root k p q
  binding : Binding k src p root.visit.call.callee.decl

def select? (k : Kind) (src : Program) (p : Checked) (q : CheckedProc) : Option (Plan k src p q) := do
  guard (q.code.any (fun ins => match ins with
    | .step (.call name ..) .. => (p.findProc? name).any (·.decl.foreignSymbol == some (symbol k))
    | _ => false))
  let root ← Transfer.exchange? (Probe.reader p k none) q (symbol k) (Probe.initial k) (Probe.request false) (Probe.request ·) id (Probe.initial k ·)
  return ⟨root,←bind? k src p root.visit.call.callee⟩

def dummy : (k : Kind) → Packet k
  | .read => .word 0
  | .weigh => ⟨0,.word 0,#[].toSubarray⟩

def sample (k : Kind) (policy : RunPolicy) (m : Memory) (bias : UInt64) (r : Word) : Probe.Sample k none :=
  ⟨⟨bias,dummy k,r.getD 0,m,policy⟩,fun _ h => by cases h⟩

variable {k : Kind} (h : Plan k src p q)

private theorem prepare (x : Probe.Sample k none) :
    (Probe.env k none x).slots (Probe.initial k) = slots (arguments k x.val.bias) := by cases k <;> rfl

private theorem finish_ :
    (Probe.env k none (sample k policy m bias r)).slots (Probe.initial k r.isSome) =
      slots (arguments k bias) r := by cases k <;> cases r <;> rfl

include h in
theorem Plan.reply {oracle : Provider.Oracle σ} (r : Word)
    (ans : Transfer.Replied oracle (symbol k) (slots (receiver bias)) m log
      ⟨r.isSome,slots (receiver bias) r,m⟩ final) :
    Transfer.Unique p policy oracle q (slots (arguments k bias)) m log r.isSome (slots (arguments k bias) r) final := by
  let x := sample k policy m bias r
  let env := Probe.env k none x
  have returned : env.slots (Probe.request r.isSome) = slots (receiver bias) r := by cases r <;> rfl
  have because : Transfer.Replied oracle (symbol k) (env.slots (Probe.request false)) (env.memory 0) log
      ⟨r.isSome,env.slots (Probe.request r.isSome),env.memory 0⟩ final := by rw [returned]; exact ans
  have run_ := h.root.unique (x := x) because
  rw [prepare,finish_] at run_
  exact run_

theorem Plan.replay (enough : h.binding.handler.bound ≤ n) (host : Script k) (bias : UInt64) (mem : Memory) (log : List (Turn k)) :
    let j := host.journal bias
    Transfer.Replays (h.binding.driver host policy n) p policy q (slots (arguments k bias)) mem log
      j.result.isSome (slots (arguments k bias) j.result) (log ++ j.turns) :=
  (h.reply _ (h.binding.replies host policy enough)).replays (h.binding.coherent host policy)

theorem Plan.once (enough : h.binding.handler.bound ≤ n) (packet : Packet k) (bias : UInt64) (mem : Memory) (log : List (Turn k)) :
    let r := returns bias k packet
    Transfer.Replays (h.binding.driver (BorrowedCallback.once packet) policy n) p policy q (slots (arguments k bias)) mem log
      r.isSome (slots (arguments k bias) r) (log ++ [⟨packet,none,r⟩]) := by
  simpa only [one] using h.replay (policy := policy) enough (BorrowedCallback.once packet) bias mem log

end Vive.Core.Reference.Library.BorrowedCallback
