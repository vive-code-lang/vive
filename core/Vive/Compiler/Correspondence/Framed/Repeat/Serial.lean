-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Repeat.Result
import Vive.Compiler.Correspondence.Framed.Publications

/-! The checked source boundary identifies the call performed by the
    current activation at any point in a hosted execution. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order.Serial (Stack Entry Visit Joint)
open Core.Reference.Machine (Span)

namespace Repeat

structure Produced (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (entry : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) (x : Places)
    (at_ : Visit σ) (call : Call p.graph) (n : UInt64) (seed : Reference.Value) : Prop where
  order : start.events <+: at_.events
  host : start.host = at_.host
  prepare : ∃ steps, Span p.graph policy steps (.next ⟨entry.proc,start.pc,start.slots⟩ ks start.mem)
    (.next ⟨entry.proc,at_.pc,at_.slots⟩ ks at_.mem)
  here : at_.here p policy oracle entry x.first
  site : Selected entry.proc at_.pc x call
  result : Reply p.graph policy ⟨entry.proc,at_.pc,at_.slots⟩ ks at_.mem x call n seed

end Repeat

/-- Each reached source repetition resumes its caller in the state
    specified by one allocation request and the original seed. -/
theorem Body.Properties.serial_repeat {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i entry before issued events,
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      ∀ w ∈ prog.repeats.toList, Capture.lookup b.script w.first = .ok i →
        ∃ x at_ call n seed, Repeat.Resolved w b.script f.proc x ∧
          Repeat.Produced (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ ks
            ⟨f.pc,f.slots,events,current,host⟩ x at_ call n seed := by
  have width := (typed _ _ _ _ prefix_).width
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix width prefix_
  refine ⟨i,entry,before,issued,events,saved,now,?_⟩
  intro w member key
  obtain ⟨x,resolved,route⟩ := claims.repeats prog program w member
  cases Except.ok.inj (key.symm.trans resolved.first)
  obtain ⟨pc,s,m,log,k,⟨call,site⟩,pref,span,here⟩ := (route _ now.reached).reaches typed saved now
  obtain ⟨n,v,reply⟩ := site.reply (f:=⟨f.proc,pc,s⟩) (ks:=ks) resolved (typed.current saved here.active) here.active.actual
  exact ⟨x,⟨pc,s,log,m,host⟩,call,n,v,resolved,pref,rfl,⟨k,span⟩,here,site,reply⟩

end Vive.Compiler.Correspondence.Framed
