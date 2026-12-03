-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Certificate
import Vive.Compiler.Correspondence.Framed.CallHistory
import Vive.Compiler.Correspondence.AlignedEffects
import Vive.Compiler.Correspondence.ObservedActions

/-! The independent lexical program and its selected worker have the
    same per-activation observations. A returned call carries the
    operand history that led to it and its actual provider invocation. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Reached Effects Event Returns Together)
variable {v : Selection.Validation src input graph named root} {c : Whole.Certificate catalog v}

theorem Certificate.observations_iff (cert : Certificate c) :
    Returns cert.meaning policy oracle root args m h events ok slots mem host ↔
      Returns graph policy oracle root args m h events ok slots mem host :=
  ⟨fun ran => (ran.transport cert.forward).1,fun ran => (ran.transport cert.backward).1⟩

theorem Certificate.shared_effects (cert : Certificate c)
    (returned : Provider.Execution graph policy oracle (Machine.frame q args) [] m h (.returned ok slots) mem host)
    (target : graph.findProc? root = some q) :
    ∃ events, Returns graph policy oracle root args m h events ok slots mem host ∧
      Returns cert.meaning policy oracle root args m h events ok slots mem host ∧
      Together graph cert.meaning policy oracle events m h mem host := by
  have local_ : q.decl.nativeLeaf = none := by have := v.local_; rw [target] at this; simpa using this
  obtain ⟨events,seen⟩ := (Frame.Order.returns_iff target local_).mpr returned
  exact ⟨events,seen,seen.transport cert.backward⟩

namespace InvocationPlan
def Sent (site : InvocationPlan) (p : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (policy : RunPolicy)
    (start slots : Slots) (prior : List Event) (callee : CheckedProc) (args : Slots) (parents : List (Nat × ByteView)) :=
  prepareCall slots inv.args inv.windows = .ok (some (args,parents)) ∧
    ∃ seen, site.Staged p q inv policy start slots prior seen ∧ site.InOrder p.script seen ∧
      site.Arrived p q inv policy start prior (entrySlots callee args) seen

theorem Executes.sent {site : InvocationPlan} (checked : site.Executes s p q inv n ts ids ws policy start slots prior)
    (held : prepareCall slots ids ws = .ok (some (args,parents))) : site.Sent p q inv policy start slots prior callee args parents := by
  obtain ⟨_,_,_,rfl,_,same,timeline⟩ := checked
  exact ⟨same.trans held,timeline.arrived (same.trans held) callee⟩
end InvocationPlan

variable {request : Frame.Order.Invocation} {start slots : Slots} {h host : σ} {b : Body s ctx graph q}

/-- At a specified occurrence of a returned call in a serial history,
    the prepared arguments of the invocation on the current memory are
    exactly those from the written operands of the matching call site.
    The suffix starts in the memory and host state of its reply. -/
theorem Body.Properties.called (checked : b.Properties) (source : readProgram s q.decl.origin = .ok prog)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start last slots events)
    (effects : Effects graph policy oracle events m h mem host) (part : events = prior ++ Event.returned request ok item :: tail_) :
    ∃ pc i old ws y n,
      Actual graph q policy start pc old prior ∧ Reached (Frame.Expansion.source b) q i pc ∧
      q.code[pc]? = some (.step (.call request.name request.types request.args ws) y n) ∧
      Frame.Order.invocation old request.name request.types request.args ws = request ∧
      ∃ before state worker args parents answer after next,
        Effects graph policy oracle prior m h before state ∧ request.prepared = .ok (some (args,parents)) ∧
        Machine.findProc graph request.name = .ok worker ∧
        Provider.Invocation graph policy oracle worker args before state (.returned ok answer) after next ∧
        item = restoreParents parents answer ∧ Effects graph policy oracle tail_ after next mem host ∧
        ∀ site ∈ prog.calls.toList, ∀ inv, site.call b.script = .ok inv → inv.pc = i →
          site.Executes s (Frame.Expansion.source b) q inv request.name request.types request.args ws policy start old prior ∧
            site.Sent (Frame.Expansion.source b) q inv policy start old prior worker args parents := by
  obtain ⟨pc,old,ws,y,n,path,site,found,_⟩ := visit.returned_call part
  rw [part] at effects
  obtain ⟨before,h₀,worker,args,parents,reply,after,h₁,left,prep,pick,ran,result,right⟩ := effects.invocation
  obtain ⟨i,here,_,history⟩ := checked.invocation source size path site
  refine ⟨pc,i,old,ws,y,n,path,here,site,found,before,h₀,worker,args,parents,reply,after,h₁,left,prep,pick,ran,result,right,?_⟩
  intro cmd mem_ inv locate pos
  have eval := history cmd mem_ inv locate pos
  exact ⟨eval,eval.sent ((congrArg Frame.Order.Invocation.prepared found).trans prep)⟩

end Vive.Compiler.Correspondence.Framed
