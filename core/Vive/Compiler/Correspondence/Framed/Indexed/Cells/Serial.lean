-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.History
import Vive.Compiler.Correspondence.Framed.Indexed.Progress
import Vive.Compiler.Correspondence.Framed.Publications

/-! Obtain the enclosing value and position of a materialized read
    from an actual serial prefix, at a direct or snapshot lookup. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Core.Reference.Machine (Span)
open Frame.Order (Reached)
open Frame.Order.Serial (Entry Stack)
local instance lookupMeasure : ByteOrigin.Measure := ByteOrigin.Measure.bytes

namespace Indexed.Cells
/-- The physical read follows a finite, possibly empty preparation
    at the same lexical position. -/
def Reading (x : Query) (l : Layout) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (ks : List Machine.Continuation) (pc : Nat) (slots : Slots) (events : List Frame.Order.Event)
    (m : Memory) (host : σ) :=
  ∃ j now mem log n c seen, events <+: log ∧
    Span p.graph policy n (.next ⟨worker.proc,pc,slots⟩ ks m) (.next ⟨worker.proc,j,now⟩ ks mem) ∧
    Cursor p policy oracle worker l.pc j now log mem host ∧ Code x.kind p.graph worker.proc l j c ∧
    History x l p worker.proc policy (entrySlots worker.proc worker.args) now log seen ∧
    Loaded x l c p worker.proc policy j now mem seen

/-- A snapshot lookup consumes the same carrier value as an
    earlier concrete prefix, between evaluating its parent and
    starting its index. Its decision uses the later numeric result. -/
theorem Reading.snapshot {entry root : Entry σ} {p : Frame.Order.Program} {x : Query}
    (use : Reading x l p policy oracle entry ks pc slots events m h) (snapshot : x.snapshot)
    (saved : Stack p.graph policy oracle root entry ks) :
    ∃ j now current log n c seen parent index previous prior host rest,
      Span p.graph policy n (.next ⟨entry.proc,pc,slots⟩ ks m) (.next ⟨entry.proc,j,now⟩ ks current) ∧
      Code x.kind p.graph entry.proc l j c ∧
      History x l p entry.proc policy (entrySlots entry.proc entry.args) now log seen ∧
      let before := seen l.index.first
      Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host ⟨entry.proc,previous,before.slots⟩ ks prior host ∧
      liveAt before.slots l.src = .ok parent ∧ readArg (seen l.pc).slots l.index.value = .ok index ∧
      log = before.events ++ rest ∧ Frame.Order.Effects p.graph policy oracle rest prior host current h ∧
      Response c l p.graph entry.proc policy j now current parent index := by
  obtain ⟨j,now,mem,log,n,c,seen,_,steps,cursor,code,history,old,i,have_,sub,reply⟩ := use
  obtain ⟨_,at_,before,host,rest,prefix_,part,_,steps_⟩ := history.snapshot snapshot cursor.active saved
  simp only [Layout.receiver,Layout.sample,snapshot,↓reduceIte] at have_
  exact ⟨j,now,mem,log,n,c,seen,old,i,at_,before,host,rest,steps,code,history,prefix_,have_,sub,part,steps_,reply⟩

theorem Query.Valid.read {p : Frame.Order.Program} {root worker : Entry σ} {x : Query}
    (valid : x.Valid p worker.proc) (types : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (start : Cursor p policy oracle worker i pc slots events m host) (at_ : Reached p worker.proc i pc)
    (place : Capture.lookup p.script x.coordinate.ready = .ok i) :
    ∃ l, Prepared x p worker.proc l ∧ Reading x l p policy oracle worker ks pc slots events m host := by
  obtain ⟨l,prepared,uses⟩ := valid
  have pos := (Windows.Coordinate.resolved prepared.index.1).2.1
  cases Except.ok.inj (place.symm.trans pos)
  obtain ⟨j,now,mem,log,n,⟨c,code⟩,pref,span,here⟩ := (uses pc at_).reaches types saved start
  obtain ⟨backed,_,fits⟩ := types.current saved here.active
  have size := here.active.actual.size.symm.trans backed.backed.width
  obtain ⟨seen,times⟩ := prepared.history size here.lexical
  exact ⟨l,prepared,j,now,mem,log,n,c,seen,pref,span,here,code,times,
    times.loaded code ⟨_,size,here.active.actual.visit⟩ backed fits⟩

end Indexed.Cells

theorem Body.Properties.serial_lookup {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (typed : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i entry before issued events,
      Reached (Frame.Expansion.source b) f.proc i f.pc ∧
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Indexed.Cursor (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      ∀ x ∈ prog.lookups.toList, Capture.lookup b.script x.coordinate.ready = .ok i →
        ∃ l, Indexed.Cells.Prepared x (Frame.Expansion.source b) f.proc l ∧
          Indexed.Cells.Reading x l (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ ks f.pc f.slots events current host := by
  have width := (typed _ _ _ _ prefix_).view.backed.width
  obtain ⟨entry,before,issued,events,i,saved,path⟩ := b.ordered.joint_prefix width prefix_
  refine ⟨i,entry,before,issued,events,path.reached,saved,path,?_⟩
  intro x member marker
  exact (claims.lookup prog program x member).read typed saved path path.reached marker

end Vive.Compiler.Correspondence.Framed
