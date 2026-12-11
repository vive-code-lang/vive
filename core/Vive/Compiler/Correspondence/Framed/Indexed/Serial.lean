-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Written
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Core.Reference.ObjectCodec.Active

/-! At the ready position in an actual provider execution, flow
    supplies the evaluated operands and the byte-origin proof supplies
    the current receiver. The next segment realizes the typed store. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Interleaving (valid)
open Interleaving.Objects (scale)
open FrameOccupancy
open Frame.Order (Visit Reached)
variable {name : String} {shape : ObjectShape}

namespace Indexed

theorem Usable.operands {g : Checked} {q : CheckedProc} {pc : Nat} {slots : Slots}
    (h : Usable a g q (states g q) pc receiver) (size : slots.size = q.decl.slots.length)
    (cert : Composition.Certificate g.declarations g name hosted) (resolved : g.findProc? name = some top)
    (ok : Composition.Inputs g.records top.decl args)
    (path : Provider.Current g policy (Composition.Supply g.records) top (entrySlots top args) ⟨q,pc,slots⟩ ks) :
    Supplied a slots receiver := by
  obtain ⟨rows,found,realizes,_,held⟩ := Composition.suppliedCurrent cert resolved ok path
  rw [states,found] at h
  obtain ⟨v,x,indices⟩ := h (realizes.size_eq.trans size)
  exact ⟨held.byteView v,held.live x,fun i mem => held.word (indices i mem)⟩

end Indexed

local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes

namespace Indexed.Views
open ObjectCodec (format concrete Writable)
variable {g : Checked} {q : CheckedProc} {initial slots : Slots} {m : Memory}

private theorem Code.layout (ok : Code g.records q rhs leaf target ty shape ps pc src idx)
    (spec : q.code.all (format g q)) : concrete target ∧ ObjectShape.describes g.records target (kind q rhs) := by
  induction ok with
  | write site _ _ types =>
    rw [←types]
    obtain ⟨k,eq⟩ := Array.getElem?_eq_some_iff.mp site
    have one := Array.all_eq_true.mp spec _ k
    simp only [eq,format,Bool.and_eq_true] at one
    exact ⟨one.1.2,one.2⟩
  | project _ _ _ _ _ _ ih => exact ih

private theorem Code.region (ok : Code g.records q rhs leaf target ty shape ps pc src idx)
    (here : ObjectCodec.Current g ⟨q,pc,slots⟩ m) (parent : readByteView slots src = .ok v) :
    valid m (scale v shape.layout.size) := by
  cases ok with
  | write site _ => exact here.occupied site parent
  | project site => exact here.parentRegion site parent

def StoreEffect (g : Checked) (q : CheckedProc) (policy : RunPolicy) (pc : Nat)
    (slots : Slots) (m : Memory) (a : Assignment) (first : Index) (rest : List Index) (r : Receiver)
    (seen : Nat → Visit) :=
  Evaluated seen a.indices ∧ ∃ v item, readByteView slots r.root = .ok v ∧ liveAt slots a.item = .ok item ∧
    valid m (scale v r.shape.layout.size) ∧ Writable r.target item ∧
    Executed g.records q policy pc slots m r.ty r.shape v (prior seen first) (keys first rest (prior seen)) r.leaf r.target item

theorem Ready.effect (at_ : Ready store p q pc policy initial slots events a first rest r seen)
    (objects : ObjectCodec.Plan p.graph) (backed : ByteOrigin.Spans p.graph ⟨q,pc,slots⟩ m)
    (cert : Composition.Certificate p.graph.declarations p.graph name hosted) (found : p.graph.findProc? name = some root)
    (input : Composition.Inputs p.graph.records root.decl args)
    (path : Provider.Current p.graph policy (Composition.Supply p.graph.records) root (entrySlots root args) ⟨q,pc,slots⟩ ks) :
    StoreEffect p.graph q policy pc slots m a first rest r seen := by
  obtain ⟨code,readable⟩ := at_.applies
  obtain ⟨⟨v,view⟩,⟨item,rhs⟩,some_⟩ := readable.operands at_.width cert found input path
  have known : Evaluated seen a.indices := by
    intro i mem
    rw [←at_.values.saved mem]
    exact some_ _ mem
  have span_ := code.region (objects.current backed) view
  obtain ⟨leaf,layout⟩ := code.layout (List.all_eq_true.mp objects.layouts _ backed.registered)
  have payload := ObjectCodec.writable leaf layout (backed.typed _ _ (Composition.source_slot rhs))
  exact ⟨known,v,item,view,rhs,span_,payload,at_.run known view span_ rhs payload⟩

end Indexed.Views

/-- For a serial prefix with typed inputs, backed views and conforming
    provider replies, reaching the ready position of a recorded typed
    view assignment suffices to identify the next machine segment and
    its precise success condition and memory update. -/
theorem Body.Properties.serial_store {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (objects : ObjectCodec.Plan g) (frames : Composition.Certificate g.declarations g name hosted)
    (resolved : g.findProc? name = some root) (inputs : Composition.Inputs g.records root.decl args)
    (views : ByteOrigin.Backing g args mem (ByteOrigin.stride g root)) (packed : (OctetLifetime.store mem).Packed)
    (replies : ByteOrigin.Replies g oracle)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i, Reached (Frame.Expansion.source b) f.proc i f.pc ∧ ∀ store ∈ prog.stores.toList, store.kind = "view" →
      Capture.lookup b.script store.rhsReady = .ok i →
        ∃ start events a first rest r seen,
          Frame.Order.Actual g f.proc policy start f.pc f.slots events ∧
          Indexed.Views.Ready store (Frame.Expansion.source b) f.proc f.pc policy start f.slots events a first rest r seen ∧
          Indexed.Views.StoreEffect g f.proc policy f.pc f.slots current a first rest r seen := by
  have active := (objects.views.active frames resolved inputs views packed replies prefix_).1
  have backed := objects.views.spans frames resolved inputs views packed replies prefix_
  obtain ⟨start,parked,history⟩ := active
  obtain ⟨events,actual⟩ := Frame.Order.traced history
  obtain ⟨i,here,store⟩ := claims.typed_store program (actual.size.symm.trans backed.width) actual
  refine ⟨i,here,?_⟩
  intro x member kind_ at_
  obtain ⟨a,first,rest,r,seen,ready⟩ := store x member kind_ at_
  exact ⟨start,events,a,first,rest,r,seen,actual,ready,ready.effect objects backed frames resolved inputs ⟨start,parked,history⟩⟩

end Vive.Compiler.Correspondence.Framed
