-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Reply
import Vive.Compiler.Correspondence.Framed.Indexed.Stages
import Vive.Compiler.Correspondence.Framed.Publications

/-! Obtain the meaning of a named, indexed path through projected
    views at the selected instruction of a serial execution. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Region.Reference (Span)
open Frame.Order.Serial (Visit Entry Stack Joint)

namespace Indexed.Views

theorem Located.syntax (ok : Located x p q r) :
    r.indices.map Index.expr = x.path.coordinates ∧ r.indices.map Index.fields = x.path.selectors :=
  Index.written x.written ok.indices

theorem Located.prefix {initial slots : Slots} (ok : Located x p q r) (at_ : Frame.Order.Projected p q policy initial pc slots log)
    (here : Frame.Order.Within r.phases.start r.stop pc) :
    ∃ trail, Frame.Order.Segment p q policy initial r.phases.start pc slots log trail ∧
      ∀ phase ∈ r.indices.map Index.phase, ∀ k ∈ [phase.first,phase.ready],
        (pc :: trail.map Prod.fst).count k = if k ≤ pc then 1 else 0 := by
  obtain ⟨trail,run,sites⟩ := ok.order.visited at_ here
  exact ⟨trail,run,fun x h k member => sites k ⟨x,h,by simpa using member⟩⟩

def Reading (p : Frame.Order.Program) (r : Request) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (start : Visit σ) :=
  ∃ (steps : Nat) (finish : Visit σ) (c : Command) (sel : Selection σ), start.events <+: finish.events ∧ finish.host = start.host ∧
    Span p.graph policy steps (.next ⟨worker.proc,start.pc,start.slots⟩ ks start.mem)
      (.next ⟨worker.proc,finish.pc,finish.slots⟩ ks finish.mem) ∧
    finish.here p policy oracle worker r.stop ∧ Lookup p policy oracle worker r c sel finish

theorem Query.Valid.read {p : Frame.Order.Program} {root worker : Entry σ} {x : Query} {start : Visit σ}
    (valid : x.Valid p worker.proc) (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : start.here p policy oracle worker i) (place : Capture.lookup p.script x.ready = .ok i) :
    ∃ r, Located x p worker.proc r ∧ Reading p r policy oracle worker ks start := by
  obtain ⟨r,loc⟩ := valid
  cases Except.ok.inj (place.symm.trans loc.location)
  obtain ⟨pc,out,mem,log,steps,⟨c,site⟩,pref,span,here⟩ := (loc.use _ now.reached).reaches types saved now
  let finish := Visit.mk pc out log mem start.host
  obtain ⟨sel,lookup⟩ := loc.loaded (finish:=finish) types saved here site
  exact ⟨r,loc,steps,finish,c,sel,pref,rfl,span,here,lookup⟩

end Indexed.Views

theorem Body.Properties.serial_view {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i entry before issued events,
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      ∀ x ∈ prog.views.toList, Capture.lookup b.script x.ready = .ok i →
        ∃ r, Indexed.Views.Located x (Frame.Expansion.source b) f.proc r ∧
          Indexed.Views.Reading (Frame.Expansion.source b) r policy oracle ⟨f.proc,entry,before,issued⟩ ks
            ⟨f.pc,f.slots,events,current,host⟩ := by
  have width := (typed _ _ _ _ prefix_).width
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix width prefix_
  exact ⟨i,entry,before,issued,events,saved,now,fun x hx marker => (claims.projected prog program x hx).read typed saved now marker⟩

end Vive.Compiler.Correspondence.Framed
