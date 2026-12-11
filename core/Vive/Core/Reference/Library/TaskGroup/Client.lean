-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.TokenMethod
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Certificate

/-! Select the methods common to group callers that use a
    temporary cancellation token. The caller-specific
    certificate identifies the actual task implementation. -/
namespace Vive.Core.Reference.Library.TaskGroup

open Dialogue (Method Target)
abbrev GroupKind := Program → Checked → CheckedProc → Type

abbrev Caller (src : Program) (p : Checked) (q : CheckedProc) :=
  Dialogue.Caller p q (Scheduled.Public.certify? src p)

structure Client (κ : GroupKind) (src : Program) (p : Checked) where
  fresh : TokenMethod p .create
  dst : Target
  submit : Method p dst
  ordinary : submit.proc.decl.nativeLeaf = none
  linked : κ src p submit.proc
  release : TokenMethod p .release

def Caller.client? (c : Caller src p q)
    (link : {g : CheckedProc} → Scheduled.Public.Certificate src p g → Option (κ src p g)) :
    Option (Client κ src p) := do
  let dst ← c.calls.named? "task_group"
  let submit ← Dialogue.method? p dst
  let fresh ← tokenMethod? p (← c.calls.named? "cancel_new") .create
  let release ← tokenMethod? p (← c.calls.named? "cancel_release") .release
  if plain : submit.proc.decl.nativeLeaf.isNone then
    return ⟨fresh,dst,submit,by simpa using plain,←link (←c.resolve submit),release⟩
  none

theorem Group.Supply.rebind {x y : Group.Input} (c : Group.Supply l x oracle_ load') (same : y.buffer = x.buffer) :
    Group.Supply l y oracle_ load' :=
  ⟨c.ports,by rw [same]; exact c.create,by rw [same]; exact c.accepted,by rw [same]; exact c.refused⟩

end Vive.Core.Reference.Library.TaskGroup
