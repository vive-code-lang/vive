-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Provider
import Vive.Core.Reference.Library.Transfer.Borrowed

/-! A concrete closure trampoline forwards the part and
    output to its worker. The worker faults immediately,
    so its diagnostic propagates through the trampoline
    and retires the empty capture. -/
namespace Vive.Core.Reference.Library.VisitLines.Cancel

open Machine
def receiver := Value.record []
def inner (v : ByteView) : Slots := #[some (.byteView v),none]

structure Trigger (p : Checked) (q : CheckedProc) where
  name : String
  worker : CheckedProc
  yes : Nat
  no : Nat
  types : List Ty
  send : q.code[0]? = some (.step (.call name types [1,2] []) yes no)
  located : findProc p name = .ok worker
  ordinary : worker.decl.nativeLeaf.isNone
  empty_ : q.decl.locals = []
  vacant : worker.decl.locals = []
  crash : worker.code[0]? = some .fault

def trigger? (p : Checked) (q : CheckedProc) : Option (Trigger p q) :=
  match send : (q.code[0]? : Option Instr) with
  | some (.step (.call name ts [1,2] []) y n) =>
    match loc : findProc p name with
    | .ok w =>
      if h : w.decl.nativeLeaf.isNone ∧ q.decl.locals.isEmpty ∧ w.decl.locals.isEmpty then
        match hit : (w.code[0]? : Option Instr) with
        | some .fault => some ⟨name,w,y,n,ts,send,loc,h.1,by simpa using h.2.1,by simpa using h.2.2,hit⟩
        | _ => none
      else none
    | .error _ => none
  | _ => none

def Trigger.message (t : Trigger p q) :=
  let d := t.worker.decl
  let loc := (d.body[0]?.map (·.location)).getD d.location
  s!"{loc}: fault in procedure '{d.sourceName}'"

private def saved (t : Trigger p q) : Continuation :=
  ⟨⟨q,0,#[some receiver,none,none]⟩,[1,2],[],t.yes,t.no⟩

private theorem first (t : Trigger p q) :
    advance p policy (frame q (args receiver v)) [] m = .ok (.next ⟨t.worker,0,inner v⟩ [saved t] m) := by
  have none_ : t.worker.decl.nativeLeaf = none := by simpa using t.ordinary
  have slots : entrySlots q (args receiver v) = args receiver v := by simp [entrySlots,t.empty_]
  have prep : prepareCall (args receiver v) [1,2] [] = .ok (some (inner v,[])) := rfl
  simp only [advance,frame,slots,t.send,prep,t.located,none_,bind,Except.bind,pure,Except.pure]
  rw [show entrySlots t.worker (inner v) = inner v by simp [entrySlots,t.vacant]]
  rfl

private theorem stop_ (t : Trigger p q) :
    advance p policy ⟨t.worker,0,inner v⟩ [saved t] m = .ok (.stop (.fault t.message) m) := by
  have parent (z : Memory) : releaseSlots (saved t).unwinding.slots z = z := by
    apply Transfer.retireOrdered
    simp [saved,receiver,Transfer.Free,release]
  have worker : releaseSlots (Frame.mk t.worker 0 (inner v)).unwinding.slots m = m := by
    apply Transfer.retireOrdered
    simp [inner,Transfer.Free,release]
  simp only [advance,t.crash,List.foldl_cons,List.foldl_nil,parent,worker]
  rfl

theorem Trigger.exec (t : Trigger p q) :
    Machine.exec p policy (fuel+2) (frame q (args receiver v)) [] m = .ok (.fault t.message,m) := by
  simp only [Machine.exec,first t,stop_ t,bind,Except.bind,pure,Except.pure]

theorem Trigger.invoke (t : Trigger p q) :
    VisitLines.invoke p policy q (fuel+2) receiver v m = .ok (.fault t.message,m) := by
  simp only [VisitLines.invoke,t.exec,decode,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Library.VisitLines.Cancel
