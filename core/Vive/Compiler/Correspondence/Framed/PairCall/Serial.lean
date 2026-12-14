-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.PairCall.Inputs
import Vive.Compiler.Correspondence.Framed.EditCall.Serial
import Vive.Compiler.Correspondence.Framed.Indexed.Progress
import Vive.Compiler.Correspondence.Framed.Publications

/-! At a reached lexical split or range request, follow the physical preparation
    to the selected adapter. Relate the complete continuation to
    the handler's behavior on the requested child windows and state. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference FrameOccupancy
open Frame.Order.Serial (Stack Entry Visit Joint)
open Core.Reference.Machine (Span)
namespace PairCall
open EditCall (Roles frameOf advance)
variable {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

structure Arrival (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (entry : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) (w : Plan) (r : Roles) where
  at_ : Visit σ
  call : Called p entry.proc at_.pc w r
  input : SlicePair.Input
  runPolicy : input.policy = policy
  memory : input.mem = at_.mem
  operands : Presents w r at_.slots input call.n
  grants : ∀ loan ∈ r.loans, Grants.Contains at_.slots at_.events loan.slot loan.path loan.target (some loan.method)
  prepared : prepareCall at_.slots call.args [] = .ok (some (input.args (w.kind r) call.n,[]))
  order : start.events <+: at_.events
  host : start.host = at_.host
  span : ∃ steps, Span p.graph policy steps (.next (frameOf entry.proc start) ks start.mem)
    (.next (frameOf entry.proc at_) ks at_.mem)
  here : at_.here p policy oracle entry r.key
  behavior : ∀ result mem final,
    Provider.Execution p.graph policy oracle (frameOf entry.proc start) ks start.mem start.host result mem final ↔
      ∃ reply mid observed, SlicePair.Behavior p.graph call.selected.handler input (w.kind r) call.n oracle at_.host reply mid observed ∧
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
  obtain ⟨x,rule,data,args⟩ := call.header.input formal.typed policy m
  have supplied_ := presents resolved args.symm
  rw [←args] at prep
  refine ⟨at_,call,x,rule,data,supplied_,issued,prep,pref,rfl,⟨k,span⟩,here,?_⟩
  intro result mem final
  have out := call.selected.invocation (x:=x) (oracle:=oracle) (stack:=ks) (host:=current.host) (result:=result) (mem:=mem) (final:=final)
    (f:=frameOf entry.proc at_) call.call prep call.found call.ordinary
  rw [rule,data] at out
  exact (advance span).trans out

end PairCall

/-- The same reached caller position justifies its resident editors and
    child grants, including the rest of each selected call's continuation. -/
theorem Body.Properties.serial_callbacks {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (frames : Composition.Certificate declarations_ g rootName hosted) (selected : g.findProc? rootName = some root)
    (inputs : Composition.Inputs g.records root.decl args)
    (supply : Provider.Supplies g oracle (Composition.Supply g.records))
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i slots before issued events,
      let entry := Entry.mk f.proc slots before issued
      let visit := Visit.mk f.pc f.slots events current host
      let source := Frame.Expansion.source b
      Stack g policy oracle ⟨root,args,mem,state⟩ entry ks ∧ visit.here source policy oracle entry i ∧
      (∀ w ∈ prog.editors.toList, (w.opening b.script).map (·.key) = .ok i →
        ∃ r, EditCall.Resolved s w b.script f.proc r ∧ Nonempty (EditCall.Arrival source policy oracle entry ks visit w r)) ∧
      (∀ w ∈ prog.pairs.toList, (w.call.opening b.script).map (·.key) = .ok i →
        ∃ r, PairCall.Resolved s w b.script f.proc r ∧ Nonempty (PairCall.Arrival source policy oracle entry ks visit w r)) := by
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix (typed _ _ _ _ prefix_).width prefix_
  refine ⟨i,entry,before,issued,events,saved,now,?_,?_⟩
  · intro w member key
    obtain ⟨r,resolved,route⟩ := claims.callbacks prog program w member
    rw [resolved.key] at key
    cases Except.ok.inj key
    exact ⟨r,resolved,EditCall.arrives typed frames selected inputs supply saved now resolved (route _ now.reached)⟩
  · intro w member key
    obtain ⟨r,resolved,route⟩ := claims.pairs prog program w member
    rw [resolved.key] at key
    cases Except.ok.inj key
    exact ⟨r,resolved,PairCall.arrives typed frames selected inputs supply saved now resolved (route _ now.reached)⟩

end Vive.Compiler.Correspondence.Framed
