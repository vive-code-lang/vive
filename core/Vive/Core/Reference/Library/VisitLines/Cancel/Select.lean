-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Cancel.Trigger
import Vive.Core.Reference.Library.Transfer.Raised
import Vive.Core.Reference.Library.Adapter.Structure

/-! The cancellation fixture passes an empty receiver to
    the scanner. Ordinary refusal takes a recovery path
    with its selected literal; a callback fault follows
    the exceptional path. -/
namespace Vive.Core.Reference.Library.VisitLines.Cancel

abbrev Cell := Adapter.Symbol Unit (Adapter.Payload Unit Unit)
abbrev Cells := Adapter.Structured Unit Unit
structure Input where
  data : ByteView
  total : UInt64
  policy : RunPolicy
  mem : Memory

def params (s : Input) : Adapter.Env Unit Unit :=
  ⟨fun _ => s.total,fun _ => .byteView s.data,s.policy,fun _ => s.mem,0,#[]⟩
abbrev env := Adapter.World.structured params
def reader (p : Checked) : Adapter.Reader env p where
  primitive := Adapter.structured? params

def bytes : Cell := .object (.atom ())
def context : Cell := .object (.tuple [])
def sum : Cell := .word (.ref ())
def input : Cells := #[bytes,.vacant]
def requested : Cells := #[context,bytes,.vacant]
def received (tag : Bool) : Cells := #[context,bytes,if tag then sum else .vacant]
def result (offset : UInt64) (tag : Bool) : Cells := #[bytes,if tag then sum else .word (.lit offset)]
def output (v : ByteView) (n : UInt64) : Slots := #[some (.byteView v),word n]

theorem kept (s : Input) (vals : Cells) : Transfer.Borrowed ((env s).slots vals) := by
  apply Transfer.borrowed
  · intro _ mem
    change release (.byteView _) _ = _
    rw [release]
  · intro i v bad
    change (#[] : Slots)[i]? = some (some v) at bad
    simp at bad

abbrev Root (p : Checked) (q : CheckedProc) (offset : UInt64) :=
  Transfer.Exchange env p q symbol input requested received (fun _ => true) (result offset)

structure Plan (src : Program) (p : Checked) (q : CheckedProc) where
  fallback : UInt64
  root : Root p q fallback
  binding : Binding src p root.visit.call.callee.decl
  trigger : Trigger p binding.proc

def select? (src : Program) (p : Checked) (q : CheckedProc)
    (calls : Dialogue.Callees := Dialogue.callees p q) : Option (Plan src p q) := do
  guard (calls.foreign symbol)
  for ins in q.code do
    if let .step (.set _ (.lit fallback)) .. := ins then
      if let some root := Transfer.exchange? (reader p) q symbol input requested received (fun _ => true) (result fallback) then
        let bound ← VisitLines.bind? src p root.visit.call.callee
        return ⟨fallback,root,bound,←trigger? p bound.proc⟩
  none

variable (s : Plan src p q) {oracle : Provider.Oracle σ} {host : Provider.Synchronous.Service σ}

theorem Plan.ordinary (raw : Transfer.Replied oracle symbol (args receiver v) m h
    ⟨a.isSome,published receiver v a,m⟩ k) :
    Transfer.Unique p policy oracle q (inner v) m h true (output v (a.getD s.fallback)) k := by
  cases a with
  | none => exact s.root.unique (b := false) (x := ⟨v,0,policy,m⟩) raw
  | some w => exact s.root.unique (b := true) (x := ⟨v,w,policy,m⟩) raw

theorem Plan.fault (raw : host s.root.visit.call.callee.decl (args receiver v) m h = .ok (.fault why,mem,k)) :
    Provider.Synchronous.Raised host p policy (Machine.frame q (inner v)) [] m h (.fault why) mem k :=
  s.root.raised (x := ⟨v,0,policy,m⟩) raw (kept _ _)

end Vive.Core.Reference.Library.VisitLines.Cancel
