-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Route
import Vive.Compiler.Correspondence.Framed.Indexed.Run

/-! The final instruction either publishes the member of the first
    complete logical row, or refuses in its current memory. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order.Serial (Visit Entry Stack)
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes

structure Selection (σ : Type) where
  prior : Visit σ
  parent : ByteView
  index : UInt64
  parts : List (Part Nat)

def Selection.expected (choice : Selection σ) (rs : List Record) (r : Request) (item : Reference.Value) :=
  Selects rs r.ty r.shape choice.prior.mem choice.parent choice.index.toNat choice.parts r.leaf item

def Selection.reply (choice : Selection σ) (rs : List Record) (r : Request) (finish : Visit σ) (out : Effect) :=
  (∃ x, choice.expected rs r x ∧ out = ⟨true,finish.slots.set! r.dst (some x),finish.mem⟩) ∨
    ((¬∃ x, choice.expected rs r x) ∧ out = ⟨false,finish.slots,finish.mem⟩)

structure Lookup (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (r : Request) (cmd : Command) (sel : Selection σ) (finish : Visit σ) : Prop where
  trail : Trace p policy oracle worker r.stop r.point r.parts sel.prior sel.index sel.parts finish
  carrier : readByteView sel.prior.slots r.root = .ok sel.parent
  site : Reads p worker.proc finish.pc r.dst r.last r.target cmd
  size : r.dst < finish.slots.size
  reply : ∀ out, runOp policy finish.slots finish.mem (cmd.op r.dst r.last r.target) = .ok out ↔
    sel.reply p.graph.records r finish out

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {finish : Visit σ} {sel : Selection σ} {c : Command} {r : Request} {item : Reference.Value}

theorem Located.loaded (loc : Located x p worker.proc r)
    (typed : Typed p.graph policy oracle root) (saved : Stack p.graph policy oracle root worker ks)
    (now : finish.here p policy oracle worker r.stop) (site : Reads p worker.proc finish.pc r.dst r.last r.target c) :
    ∃ sel, Lookup p policy oracle worker r c sel finish := by
  obtain ⟨current,_,fits⟩ := typed.current saved now.active
  have width : finish.slots.size = worker.proc.decl.slots.length := current.backed.width
  obtain ⟨out,run⟩ := fits.runs (policy:=policy) (mem:=finish.mem) (site.inputs (fits.realizes.size_eq.trans width))
  obtain ⟨child,index,view,pos,_⟩ := current.observedRead site.read run
  have path : Seen worker.proc policy finish.pc finish.slots :=
    ⟨_,now.active.actual.size.symm.trans width,now.active.actual.visit⟩
  obtain ⟨old,parent,i,vals,trace,source,same⟩ := loc.route.read typed saved now view ((path.same site.arg).symm.trans pos)
  let sel := Selection.mk old parent i vals
  refine ⟨sel,trace,source,site,width.symm ▸ site.output,?_⟩
  intro result
  have spec := current.read (policy:=policy) (out:=result) site.read view pos
  simpa only [ObjectCodec.Reading,Selection.reply,Selection.expected,sel,same,Command.op] using spec

theorem Lookup.origin (h : Lookup p policy oracle worker r c sel finish)
    (saved : Stack p.graph policy oracle root worker ks) :
    Provider.Prefix p.graph policy oracle root.proc root.args root.mem root.host
      ⟨worker.proc,sel.prior.pc,sel.prior.slots⟩ ks sel.prior.mem sel.prior.host := by
  have act := h.trail.start.1.active
  exact act.actual.extend act.effects saved.entered

theorem Lookup.accepted (h : Lookup p policy oracle worker r c sel finish) :
    (∃ out, runOp policy finish.slots finish.mem (c.op r.dst r.last r.target) = .ok out ∧ out.ok = true) ↔
      ∃ v, sel.expected p.graph.records r v := by
  constructor
  · rintro ⟨_,ran,ok⟩
    rcases (h.reply _).mp ran with ⟨x,found,_⟩ | ⟨_,rfl⟩
    · exact ⟨x,found⟩
    · contradiction
  · rintro ⟨x,hx⟩
    exact ⟨_,(h.reply _).mpr (.inl ⟨x,hx,rfl⟩),rfl⟩

theorem Lookup.published (h : Lookup p policy oracle worker r c sel finish) (got : sel.expected p.graph.records r item) :
    let slots := finish.slots.set! r.dst (some item)
    liveAt slots r.dst = .ok item ∧
      Machine.advance p.graph policy ⟨worker.proc,finish.pc,finish.slots⟩ ks finish.mem =
        .ok (.next ⟨worker.proc,c.yes,slots⟩ ks finish.mem) := by
  have ran := (h.reply _).mpr (.inl ⟨item,got,rfl⟩)
  exact ⟨by simp [liveAt,Array.set!_eq_setIfInBounds,h.size],Frame.Order.proceed (f:=⟨worker.proc,finish.pc,finish.slots⟩) h.site.read ran⟩

theorem Lookup.refusal (h : Lookup p policy oracle worker r c sel finish) (absent : ¬∃ x, sel.expected p.graph.records r x) :
    Machine.advance p.graph policy ⟨worker.proc,finish.pc,finish.slots⟩ ks finish.mem =
      .ok (.next ⟨worker.proc,c.no,finish.slots⟩ ks finish.mem) :=
  Frame.Order.proceed (f:=⟨worker.proc,finish.pc,finish.slots⟩) h.site.read ((h.reply _).mpr (.inr ⟨absent,rfl⟩))

end Vive.Compiler.Correspondence.Framed.Indexed.Views
