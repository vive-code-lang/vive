-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Written
import Vive.Compiler.Correspondence.Framed.Indexed.Progress

/-! At the ready position in an actual provider execution, flow
    supplies the evaluated operands and the byte-origin proof supplies
    the current receiver. The next segment realizes the typed store. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Interleaving (valid)
open Interleaving.Objects (scale)
open FrameOccupancy
open Frame.Order (Visit)
open Frame.Order.Serial (Joint Stack)
variable {shape : ObjectShape}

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
    (objects : ObjectCodec.Plan p.graph) (here : Indexed.Current p.graph ⟨q,pc,slots⟩ m) :
    StoreEffect p.graph q policy pc slots m a first rest r seen := by
  obtain ⟨code,readable⟩ := at_.applies
  obtain ⟨_,held⟩ := here.slots
  obtain ⟨root,arg,indices⟩ := readable (held.realizes.size_eq.trans at_.width)
  obtain ⟨v,view⟩ := held.byteView root
  obtain ⟨item,rhs⟩ := held.live arg
  have backed := here.view.backed
  have known : Evaluated seen a.indices := by
    intro i mem
    rw [←at_.values.saved mem]
    exact held.word (indices _ mem)
  have span_ := code.region here.view view
  obtain ⟨leaf,layout⟩ := code.layout (List.all_eq_true.mp objects.layouts _ backed.registered)
  have payload := ObjectCodec.writable leaf layout (backed.typed _ _ (Composition.source_slot rhs))
  exact ⟨known,v,item,view,rhs,span_,payload,at_.run known view span_ rhs payload⟩

end Indexed.Views

/-- Loan cleanup and local rearrangements at the post-RHS boundary
    reach the store in the same activation. Its indices still use the
    original reads and its update applies to the current receiver. -/
theorem Body.Properties.serial_store {f : Machine.Frame} {b : Body s ctx g f.proc} (claims : b.Properties)
    (program : readProgram s f.proc.decl.origin = .ok prog)
    (objects : ObjectCodec.Plan g) (types : Indexed.Typed g policy oracle ⟨root,args,mem,state⟩)
    (prefix_ : Provider.Prefix g policy oracle root args mem state f ks current host) :
    ∃ i entry before issued events,
      Stack g policy oracle ⟨root,args,mem,state⟩ ⟨f.proc,entry,before,issued⟩ ks ∧
      Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i f.pc f.slots events current host ∧
      ∀ store ∈ prog.stores.toList, store.kind = "view" → Capture.lookup b.script store.rhsReady = .ok i →
        ∃ steps pc slots m log a first rest r seen,
          events <+: log ∧
          Machine.Span g policy steps (.next f ks current) (.next ⟨f.proc,pc,slots⟩ ks m) ∧
          Joint (Frame.Expansion.source b) policy oracle ⟨f.proc,entry,before,issued⟩ i pc slots log m host ∧
          Indexed.Views.Ready store (Frame.Expansion.source b) f.proc pc policy (entrySlots f.proc entry) slots log a first rest r seen ∧
          Indexed.Views.StoreEffect g f.proc policy pc slots m a first rest r seen := by
  obtain ⟨entry,before,issued,events,i,saved,now⟩ := b.ordered.joint_prefix (types _ _ _ _ prefix_).width prefix_
  refine ⟨i,entry,before,issued,events,saved,now,?_⟩
  intro store member kind_ marker
  obtain ⟨a,prepared,code,_⟩ := claims.stores prog program store member
  obtain ⟨first,rest,r,indices,origin,sites⟩ := code kind_
  cases Except.ok.inj (marker.symm.trans prepared.2.2.1)
  obtain ⟨pc,slots,m,log,n,at_,pref,span,here⟩ := (sites _ now.reached).reaches types saved now
  have holds := types.current saved here.active
  have actual := here.active.actual
  have size := actual.size.symm.trans holds.width
  obtain ⟨seen,staged⟩ := prepared.staged size here.lexical
  have ready := Indexed.Views.Ready.mk prepared indices ⟨_,size,actual.visit⟩ holds.width staged origin at_
  exact ⟨n,pc,slots,m,log,a,first,rest,r,seen,pref,span,here,ready,ready.effect objects holds⟩

end Vive.Compiler.Correspondence.Framed
