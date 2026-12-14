-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Inputs
import Vive.Compiler.Correspondence.Framed.Indexed.Progress
import Vive.Compiler.Correspondence.Framed.Grants.Delivery

/-! At a reached lexical edit.call, follow the physical preparation
    to the selected adapter. Relate the complete continuation to
    the handler's behavior on the requested resident and state. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference FrameOccupancy
open Frame.Order.Serial (Stack Entry Visit)
open Core.Reference.Machine (Span)
namespace EditCall
variable {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem advance {result : Machine.Stop} (path : Span g policy steps a b) :
    Provider.After g policy oracle a h result m final ↔ Provider.After g policy oracle b h result m final := by
  induction path with
  | nil => rfl
  | next step _ ih => exact (Provider.Execution.after step).trans ih

def frameOf (q : CheckedProc) (v : Visit σ) : Machine.Frame := ⟨q,v.pc,v.slots⟩

theorem Opening.Issued.delivered {x : Opening} {p : Frame.Order.Program}
    (h : x.Issued p.graph q args) (size : s.size = q.decl.slots.length)
    (path : Frame.Order.Actual p.graph q policy start pc s log)
    (call : q.code[pc]? = some (.step (.call n ts args ws) y no)) :
    ∀ r ∈ x.loans, Grants.Contains s log r.slot r.path r.target (some r.method) := by
  intro r member
  obtain ⟨use_,issued⟩ := h r member
  exact issued.image (path.size.symm.trans size) path call use_

structure Arrival (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (entry : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) (w : Plan) (r : Roles) where
  at_ : Visit σ
  call : Called p entry.proc at_.pc w r
  input : ResidentEdit.Input
  kind : input.owner.kind = call.selected.kind
  runPolicy : input.policy = policy
  memory : input.mem = at_.mem
  operands : Presents r at_.slots input call.selected.states
  grants : ∀ loan ∈ r.loans, Grants.Contains at_.slots at_.events loan.slot loan.path loan.target (some loan.method)
  prepared : prepareCall at_.slots call.args [] = .ok (some (input.args call.selected.states,[]))
  order : start.events <+: at_.events
  host : start.host = at_.host
  span : ∃ steps, Span p.graph policy steps (.next (frameOf entry.proc start) ks start.mem)
    (.next (frameOf entry.proc at_) ks at_.mem)
  here : at_.here p policy oracle entry r.key
  behavior : ∀ (well : input.owner.Well) result mem final,
    Provider.Execution p.graph policy oracle (frameOf entry.proc start) ks start.mem start.host result mem final ↔
      ∃ reply mid observed, call.selected.proof.behavior input kind well oracle at_.host reply mid observed ∧
        Provider.Continues p.graph policy oracle ((frameOf entry.proc at_).save call.args [] call.yes call.no) ks reply mid observed result mem final

variable {entry root : Entry σ} {current : Visit σ}

theorem arrives (typed : Indexed.Typed p.graph policy oracle root)
    (frames : Composition.Certificate declarations_ p.graph rootName hosted) (selected : p.graph.findProc? rootName = some root.proc)
    (inputs : Composition.Inputs p.graph.records root.proc.decl root.args)
    (supply : Provider.Supplies p.graph oracle (Composition.Supply p.graph.records))
    (saved : Stack p.graph policy oracle root entry ks) (cursor : current.here p policy oracle entry r.key)
    (resolved : Resolved src w p.script entry.proc r)
    (route : Indexed.Approach p entry.proc r.key (fun j => Nonempty (Called p entry.proc j w r)) current.pc) :
    Nonempty (Arrival p policy oracle entry ks current w r) := by
  obtain ⟨pc,slots,m,log,k,⟨call⟩,pref,span,here⟩ := route.reaches typed saved cursor
  let at_ : Visit σ := ⟨pc,slots,log,m,current.host⟩
  have before := here.active.actual.extend here.active.effects saved.entered
  have active := before.current supply
  have width := (typed.current saved here.active).width
  have issued := call.issued.delivered width here.active.actual call.call
  have prep := call.toDispatch.prepare width here.active.actual
  have found : Machine.findProc p.graph call.name = .ok call.callee := by rw [Machine.findProc,call.found]
  have formal := frames.called selected inputs active call.call found prep
  obtain ⟨x,kind,rule,data,args⟩ := call.selected.header.input formal.typed policy m
  have supplied_ := presents resolved.receiver (by rw [kind,call.child]) args.symm
  rw [←args] at prep
  refine ⟨at_,call,x,kind,rule,data,supplied_,issued,prep,pref,rfl,⟨k,span⟩,here,?_⟩
  intro well result mem final
  have out := call.selected.proof.atCall (host:=current.host) (result:=result) (mem:=mem) (final:=final)
    (f:=frameOf entry.proc at_) x kind well call.call prep call.found call.ordinary frames selected inputs supply (by rwa [rule])
  rw [rule,data] at out
  exact (advance span).trans out

end EditCall

end Vive.Compiler.Correspondence.Framed
