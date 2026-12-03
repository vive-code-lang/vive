-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Spec

/-! Resolve the four methods reached from the public group and
    check that creation, dispatch and recovery agree about
    the element type stored in the shared queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Dialogue (Method)

structure Linked (source : Program) (p : Checked) (q : CheckedProc) where
  cert : Certificate p q
  query : Atomic p cert.bindings.query .requested
  create : Method p cert.bindings.create
  creator : SharedCell.Creation.Certificate p create.proc
  opens : create.proc.decl.nativeLeaf = none
  size : create.proc.decl.args.length = 3
  workers : Method p cert.bindings.workers
  dispatch : Workers.Linked source p workers.proc
  recover : Method p cert.bindings.recover
  receipt : Recovery.Linked p recover.proc
  closes : recover.proc.decl.nativeLeaf = none
  workerType : dispatch.element = creator.element
  closeType : receipt.element = creator.element

def link? (source : Program) (p : Checked) (q : CheckedProc) : Option (Linked source p q) := do
  let cert ← certify? p q
  let b := cert.bindings
  let query ← atomic? p b.query .requested
  let create ← Dialogue.method? p b.create
  let creator ← SharedCell.Creation.certify? p create.proc
  let workers ← Dialogue.method? p b.workers
  let dispatch ← Workers.link? source p workers.proc
  let recover ← Dialogue.method? p b.recover
  let receipt ← Recovery.link? p recover.proc
  if ok : create.proc.decl.nativeLeaf.isNone ∧ create.proc.decl.args.length = 3 ∧ recover.proc.decl.nativeLeaf.isNone ∧
      dispatch.element = creator.element ∧ receipt.element = creator.element then
    return ⟨cert,query,create,creator,by simpa using ok.1,ok.2.1,workers,dispatch,recover,receipt,
      by simpa using ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  none

variable (l : Linked source p q)
abbrev Linked.element := l.creator.element
abbrev Linked.bindings := l.cert.bindings
abbrev Linked.act := l.dispatch.act
abbrev Linked.valid := l.dispatch.valid

end Vive.Core.Reference.Library.TaskGroup.Group
