-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallHistory
import Vive.Compiler.Correspondence.Framed.Custody.Receipt

/-! The value of a written loan has two readings. It comes from
    the named path in the ordered lexical operand history. Its
    concrete acquisition leaves its owner available throughout
    the suffix leading to the consuming invocation. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Projected Reached Visit Event)
variable {p : Frame.Order.Program} {q : CheckedProc} {policy : RunPolicy}
  {start s : Slots} {pc : Nat} {log : List Event}

namespace InvocationPlan

def Protected (plan : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation)
    (policy : RunPolicy) (start : Slots) (pc : Nat) (s : Slots) (log : List Event) :=
  ∃ seen, plan.InOrder p.script seen ∧
    ∀ (k : Nat) e name keys, plan.arguments.expanded[k]? = some e → plan.arguments.scope.loan? e = some (name,keys) →
      ∃ f pos dst marker owner base path sample raw ref,
        plan.arguments.formals[k]? = some f ∧ inv.Argument plan.signature f.name pos dst ∧
        Capture.operand p.script name = .ok (.reg owner) ∧ plan.SampleAt p.script k name (some (.loan,keys)) marker ∧
        Projected p q policy start marker (seen marker).slots (seen marker).events ∧ (seen marker).events <+: log ∧
        FieldLoan.Follows p (seen marker).slots owner keys ref .loan ∧
        Custody.Receipt p q policy start pc s log owner keys base path dst sample raw ref ∧
        ∀ callee actual parents, prepareCall s inv.args inv.windows = .ok (some (actual,parents)) →
          (entrySlots callee actual)[pos]? = some (some (.reference ref))

theorem Timeline.custody {plan : InvocationPlan} {inv : Invocation}
    (reads : plan.Timeline p q inv policy start s log) (size : start.size = q.decl.slots.length)
    (actual : Actual p.graph q policy start pc s log) (call : q.code[pc]? = some (.step (.call n ts inv.args ws) y f))
    (arrived : Reached p q inv.pc pc) :
    plan.Protected p q inv policy start pc s log := by
  obtain ⟨seen,order,_,get⟩ := reads
  refine ⟨seen,order,?_⟩
  intro k e name keys arg loan
  obtain ⟨x,formal,pos,slot,hit,param,key,sel,first⟩ := get _ _ arg
  obtain ⟨r,known,origin,kind⟩ := Arguments.observed arg hit (PlaceScope.reference loan)
  obtain ⟨src,mode,grant,typed,at_,past,pref,_,received,plain⟩ := first r known
  rw [kind,origin] at typed grant
  rw [kind] at received
  change liveAt s slot = mode.load _ src at received
  obtain ⟨owner,base,path,root,idx,all⟩ := grant
  obtain ⟨_,_,_,same,other,rfl,rfl⟩ := Framed.Invocation.input.selected typed
  cases Except.ok.inj (same.symm.trans root)
  cases Except.ok.inj (other.symm.trans idx)
  rw [key] at sel
  have member : inv.args[pos]? = some slot := by obtain ⟨_,_,_,_,h⟩ := sel; exact h
  obtain ⟨sample,raw,v,receipt⟩ := all.receipt idx size actual call (List.mem_of_getElem? member) arrived
  refine ⟨formal,pos,slot,_,owner,base,path,sample,raw,v,param,sel,root,⟨x,r,hit,known,by simp [InputRead.origin,kind,origin],at_⟩,past,pref,?_,receipt,?_⟩
  · rw [FieldLoan.Follows.read idx]
    have projected := received.symm.trans receipt.received
    simp only [Frame.Lifetime.Mode.load] at projected
    obtain ⟨a,old,eq⟩ := Result.bind_ok projected
    cases eq
    exact old
  · exact fun _ _ _ ready => Frame.prepared_value member plain receipt.received ready

end InvocationPlan

/-- Every explicitly borrowed operand of a recorded logical call
    selects the same value in the source history and in a physical
    acquisition. The caller protects all represented components of
    the source slot until it passes the reference to the worker. -/
theorem Body.Properties.custody {b : Body src ctx graph q} (proof : b.Properties)
    (read_ : readProgram src q.decl.origin = .ok program) (size : start.size = q.decl.slots.length)
    (actual : Actual graph q policy start pc s log) (call : q.code[pc]? = some (.step (.call n ts args ws) y f)) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧
      ∀ site ∈ program.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
        site.Executes src (Frame.Expansion.source b) q inv n ts args ws policy start s log ∧
        site.Protected (Frame.Expansion.source b) q inv policy start pc s log := by
  obtain ⟨i,at_,_,all⟩ := proof.invocation read_ size actual call
  refine ⟨i,at_,?_⟩
  intro site mem inv found use_
  have run := all site mem inv found use_
  refine ⟨run,?_⟩
  obtain ⟨_,_,_,rfl,_,_,reads⟩ := run
  exact reads.custody size actual call (use_ ▸ at_)

end Vive.Compiler.Correspondence.Framed
