-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Slots

/-! Check the methods reached by a task dispatcher, including
    its recursive self-call and its leaf lane. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open SharedCell.Edit (Endpoint endpoint?)
open Dialogue (Method Target)
open Provider (Execution Oracle)

structure Linked (source : Program) (p : Checked) (q : CheckedProc) where
  body : Certificate p q
  clone : Endpoint p body.bindings.clone .retain
  shareToken : Atomic p body.bindings.shareToken .clone
  dropToken : Atomic p body.bindings.dropToken .release
  release : Endpoint p body.bindings.release .release
  method : Method p body.bindings.lane
  plain : method.proc.decl.nativeLeaf = none
  lane : Lane.Linked source p method.proc

def link? (source : Program) (p : Checked) (q : CheckedProc) : Option (Linked source p q) := do
  let body ← certify? p q
  let method ← Dialogue.method? p body.bindings.lane
  if h : method.proc.decl.nativeLeaf.isNone then
    let clone ← endpoint? p body.bindings.clone .retain
    let shareToken ← atomic? p body.bindings.shareToken .clone
    let dropToken ← atomic? p body.bindings.dropToken .release
    let release ← endpoint? p body.bindings.release .release
    let lane ← Lane.link? source p method.proc
    return ⟨body,clone,shareToken,dropToken,release,method,by simpa using h,lane⟩
  none

variable (l : Linked source p q)

abbrev Linked.act := Lane.computes l.lane.method
abbrev Linked.valid := Lane.Accepts (Lane.suitable l.lane.method)
abbrev Linked.element := l.lane.element
abbrev Linked.bindings := l.body.bindings

theorem Linked.call (self_ : p.findProc? q.decl.name = some q) :
    l.bindings.recurse.invoke p policy oracle input m h stop mem k ↔
      Execution p policy oracle (Machine.frame q input) [] m h stop mem k := by
  simp only [Linked.bindings,l.body.identity,Dialogue.Target.invoke,Machine.findProc,self_,
    Except.ok.injEq,exists_eq_left',Provider.Invocation,l.body.local_]

end Vive.Core.Reference.Library.TaskGroup.Workers
