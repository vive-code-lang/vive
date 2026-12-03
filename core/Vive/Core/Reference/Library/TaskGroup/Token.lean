-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Ports

/-! The checked token methods read and update the actual cell
    belonging to the lane. Their calls preserve the queue, its
    share count and the interpreter memory. -/
namespace Vive.Core.Reference.Library.TaskGroup

open Cancellation (Response Change packed)
open Dialogue (visible Method Target)
open Provider (Oracle)
open Lane (ReturnsAs tokenArgs)

structure Atomic (p : Checked) (dst : Target) (op : Cancellation.Operation) extends Method p dst where
  ordinary : proc.decl.nativeLeaf = none
  size : proc.decl.args.length = (op.arguments 0).size
  cert : op.checked p proc

def atomic? (p : Checked) (dst : Target) (op : Cancellation.Operation) : Option (Atomic p dst op) := do
  let f ← Dialogue.method? p dst
  if h : f.proc.decl.nativeLeaf.isNone ∧ f.proc.decl.args.length = (op.arguments 0).size ∧ op.checked p f.proc then
    some ⟨f,by simpa using h.1,h.2.1,h.2.2⟩
  else none

variable {dst : Target} {oracle : Oracle σ} {load : σ → Store} {s : Scope}

theorem Atomic.effect {op : Cancellation.Operation} (f : Atomic p dst op)
    (port : Ports p oracle load key ty)
    (run : dst.invoke p policy oracle (op.arguments id_) m h stop mem k) :
    ∃ event, Response id_ op event (visible (op.arguments 0).size stop) ∧
      Change (load h).tokens event (load k).tokens ∧
      (load k).bank = (load h).bank ∧ (load k).shares = (load h).shares ∧ mem = m := by
  rw [f.toMethod.execution f.ordinary] at run
  obtain ⟨x,event,sent,call,move,reply⟩ := Cancellation.Operation.effect f.cert port.abi port.atomic run
  rw [f.size] at reply
  exact ⟨event,reply,move,port.separate _ _ _ _ _ _ sent call⟩

private theorem checking {start : Store} (at_ : start = s.state cell flag)
    (resp : Response s.id.token .check e seen) (move : Change start.tokens e final) :
    seen = .returned (!flag) (tokenArgs s.id) ∧ final = start.tokens := by
  cases resp
  cases move with
  | load live =>
    simp [at_,Scope.state,Cancellation.put] at live
    rw [← live]
    cases flag <;> exact ⟨rfl,rfl⟩

theorem Atomic.check (f : Atomic p dst .check) (port : Ports p oracle load key ty)
    (at_ : load h = s.state cell flag)
    (run : dst.invoke p policy oracle (tokenArgs s.id) m h stop mem k) :
    ReturnsAs stop (!flag) (tokenArgs s.id) ∧ load k = s.state cell flag ∧ mem = m := by
  obtain ⟨_,reply,move,bank,count,mem⟩ := f.effect (id_ := s.id.token) port run
  obtain ⟨seen,tokens⟩ := checking at_ reply move
  exact ⟨SharedCell.reveal seen,(Store.ext bank count tokens).trans at_,mem⟩

private theorem setting {start : Store} (at_ : start = s.state cell flag)
    (resp : Response s.id.token .request e seen) (move : Change start.tokens e final) :
    seen = .returned true (tokenArgs s.id) ∧ final = (s.state cell true).tokens := by
  cases resp
  cases move with
  | set live =>
    simp [at_,Scope.state,Cancellation.put] at live
    rw [← live,at_]
    exact ⟨rfl,put_twice⟩

theorem Atomic.request (f : Atomic p dst .request) (port : Ports p oracle load key ty)
    (at_ : load h = s.state cell flag)
    (run : dst.invoke p policy oracle (tokenArgs s.id) m h stop mem k) :
    ReturnsAs stop true (tokenArgs s.id) ∧ load k = s.state cell true ∧ mem = m := by
  obtain ⟨_,reply,move,bank,count,mem⟩ := f.effect (id_ := s.id.token) port run
  obtain ⟨seen,tokens⟩ := setting at_ reply move
  rw [at_] at bank count
  exact ⟨SharedCell.reveal seen,Store.ext bank count tokens,mem⟩

end Vive.Core.Reference.Library.TaskGroup
