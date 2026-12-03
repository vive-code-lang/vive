-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Windows.Prepare
import Vive.Core.Reference.WindowCall

/-! Connect the prepared window to the actual local worker and its
    reply. A bounds refusal is an ordinary successor of the caller,
    preserving all of its slots and memory at the point of the call. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Core Reference
open Frame.Order (Actual Reply)
variable {name : String} {slots start : Slots} {b : Binding} {q : CheckedProc} {ws : List CallWindow}
  {args : List Nat} {inv : Framed.Invocation} {seen : Prior} {pc : Nat} {plan : Plan} {p : Frame.Order.Program}

namespace Invocation
variable (h : Invocation plan src p q inv name ts args ws policy start slots log xs seen)

include h
theorem carrier (size : start.size = q.decl.slots.length) (run : Actual p.graph q policy start pc slots log)
    (call : q.code[pc]? = some (.step (.call name ts args ws) y n)) (mem : b ∈ xs)
    (get : readByteView slots b.parent = .ok parent) :
    Capture.operand p.script (plan.names.place b.view.parent) = .ok (.reg b.carrier.owner) ∧
      (readByteView slots b.carrier.owner = .ok parent ∨ b.carrier.Issued p.graph q policy start slots log parent) := by
  obtain ⟨owner,lease⟩ := (h.layout.2.2.2.2.2 _ mem).1
  exact ⟨owner,lease.origin size run call (List.mem_of_getElem? (h.index mem)) get⟩

theorem entry (ok : prepareCall slots args ws = .ok (some (values,parents))) (callee : CheckedProc) :
    ∀ b ∈ xs, b.Passed slots seen (entrySlots callee values) := by
  intro b mem
  obtain ⟨parent,first,count,coords,bound,stored⟩ := h.passed ok b mem
  have size := (Array.getElem?_eq_some_iff.mp stored).1
  exact ⟨parent,first,count,coords,bound,by rwa [entrySlots,Array.getElem?_append_left size]⟩

theorem restored (ok : prepareCall slots args ws = .ok (some (values,parents))) (mem : b ∈ xs)
    (size : values.size ≤ returned.size) :
    (restoreParents parents returned)[b.view.position]! = slots[b.parent]! := by
  have member : b.window ∈ inv.windows := h.layout.2.2.1 ▸ List.mem_map_of_mem mem
  have arg := h.index mem
  have enough := (List.getElem?_eq_some_iff.mp arg).1
  rw [←prepare_size ok] at enough
  exact restore_window (h.applies.2.2.2.2.trans ok) member arg (Nat.lt_of_lt_of_le enough size)

theorem worker (reply : Reply p.graph policy (Frame.Order.invocation slots name ts args ws) ok result_)
    (target : p.graph.findProc? name = some callee) (ordinary : callee.decl.nativeLeaf = none) :
    ∃ values parents supply ret returned, prepareCall slots args ws = .ok (some (values,parents)) ∧
      Provider.History p.graph policy supply callee (entrySlots callee values) ret returned ∧
      callee.code[ret]? = some (.ret ok) ∧ result_ = restoreParents parents returned ∧
      ∀ b ∈ xs, b.Passed slots seen (entrySlots callee values) ∧ result_[b.view.position]! = slots[b.parent]! := by
  obtain ⟨a,parents,supply,i,out,ready,path,exit_,rfl⟩ := reply.worker target ordinary
  have enough : a.size ≤ out.size := by rw [path.frame_size]; simp [entrySlots]
  exact ⟨a,parents,supply,i,out,ready,path,exit_,rfl,fun b mem => ⟨h.entry ready callee b mem,h.restored ready mem enough⟩⟩

end Invocation

/-- With evaluated inputs, a range exceeding its parent gives one
    successor. Memory, the slot frame, stack and oracle state are
    those at preflight, after all earlier coordinate effects. -/
theorem Invocation.refuses {f : Machine.Frame}
    (h : Invocation plan src p f.proc inv name ts args ws policy start f.slots log xs seen)
    (call : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
    (ready : ∀ b ∈ xs, b.Ready f.slots seen) (mem : b ∈ xs) (inputs : b.Coordinates f.slots seen parent first count)
    (bad : parent.length < first.toNat + count.toNat) :
    Provider.Step p.graph policy oracle f stack m host next final ↔
      next = .next {f with pc := n} stack m ∧ final = host := by
  have fail_ := (h.declined_iff ready).mpr ⟨b,mem,parent,first,count,inputs,bad⟩
  constructor
  · intro step
    exact step.preflight call fail_
  · rintro ⟨rfl,rfl⟩
    apply Provider.Step.ordinary
    simp [Machine.advance,call,fail_,bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Correspondence.Framed.Windows
