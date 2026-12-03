-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Access
import Vive.Core.Reference.Library.SharedEdit

/-! Resolve all three callees of a checked shared_with instance.
    The lock and unlock bodies must transport the same element type.
    The result keeps the actual editor selected by specialization. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open Dialogue (Target Invoked target)
open Machine (findProc)
open Provider (Invocation Execution)

structure Method (p : Checked) (dst : Target) where
  name : String
  proc : CheckedProc
  found : findProc p name = .ok proc
  target : target name proc = dst

private def method? (p : Checked) (dst : Target) : Option (Method p dst) := do
  let q ← p.procs.find? (fun c => decide (target c.decl.name c = dst))
  match found : findProc p q.decl.name with
  | .error _ => none
  | .ok proc =>
    if h : target q.decl.name proc = dst then some ⟨_,proc,found,h⟩ else none

theorem Method.runs (f : Method p dst) :
    Invoked p oracle e h dst args stop mem k ↔ Invocation p e.policy oracle f.proc (e.slots args) e.mem h stop mem k := by
  rcases f with ⟨name,proc,found,rfl⟩
  exact Dialogue.invoked_at found

structure Endpoint (p : Checked) (dst : Target) (op : Operation) extends Method p dst where
  ordinary : proc.decl.nativeLeaf = none
  binding : Binding p proc op

private def endpoint? (p : Checked) (dst : Target) (op : Operation) : Option (Endpoint p dst op) := do
  let method ← method? p dst
  if ordinary : method.proc.decl.nativeLeaf.isNone then
    let binding ← bind? p method.proc op
    return ⟨method,by simpa using ordinary,binding⟩
  none

theorem Endpoint.runs (f : Endpoint p dst op) :
    Invoked p oracle e h dst args stop mem k ↔
      Execution p e.policy oracle (Machine.frame f.proc (e.slots args)) [] e.mem h stop mem k := by
  rw [f.toMethod.runs]
  simp only [Invocation,f.ordinary]

structure Linked (p : Checked) (q : CheckedProc) where
  methods : SharedEdit.Bindings
  wrapper : SharedEdit.checked p q methods
  lock : Endpoint p methods.lock (.lock true)
  editor : Method p methods.edit
  unlock : Endpoint p methods.unlock .unlock
  same : unlock.binding.element = lock.binding.element

def link? (p : Checked) (q : CheckedProc) : Option (Linked p q) := do
  let ⟨methods,wrapper⟩ ← SharedEdit.bindings? p q
  let lock ← endpoint? p methods.lock (.lock true)
  let editor ← method? p methods.edit
  let unlock ← endpoint? p methods.unlock .unlock
  if h : unlock.binding.element = lock.binding.element then some ⟨methods,wrapper,lock,editor,unlock,h⟩ else none

end Vive.Core.Reference.Library.SharedCell.Edit
