-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Cloning

/-! Construction and replacement expose a loan for every original
    index. The proof covers arbitrary values supplied by the caller,
    partial settlement and completion after the final original. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Copying
open Reference (Value)
open Reference.Library.Collection.Cloning
open Opening (Start)
abbrev Method (lib : Inventory files) (t : Ty) (n : String) (r : Rule) := Worker lib n [t] r
variable (lib : Inventory files) (t : Ty)
def create (e : Bool) := if e then "vector_extend_from_slice" else "slice_to_vec"
def finish (early : Bool) := if early then "slice_clone_into_partial" else "slice_clone_finish"
structure Family where
  start : (e : Bool) → Method lib t (create e) (Catalog.Cloning.create e)
  next : Method lib t "slice_clone_next" Catalog.Cloning.next
  put : Method lib t "slice_clone_put" Catalog.Cloning.put
  cancel : Method lib t "slice_clone_cancel" Catalog.Cloning.cancel
  finish : (early : Bool) → Method lib t (finish early) (Catalog.Cloning.finish early)
  replace : Method lib t "slice_clone_from" Catalog.Cloning.acquire
  visit : Method lib t "slice_clone_from_next" Catalog.Cloning.visit
  write : Method lib t "slice_clone_from_put" Catalog.Cloning.replace
  settle : Method lib t "slice_clone_from_finish" Catalog.Cloning.close_
def certify : Result (Family lib t) := do
  let read n r := Worker.read lib n [t] r
  return ⟨← Worker.both fun e => read (create e) (Catalog.Cloning.create e),
    ←read _ _,←read _ _,←read _ _,
    ← Worker.both fun early => read (finish early) (Catalog.Cloning.finish early),
    ←read _ _,←read _ _,←read _ _,←read _ _⟩
variable {lib t} (f : Family lib t)
namespace Build
variable (s : Start) (e : Bool) (ys : List Value)
def partial_ :=
  let b := s.progress e ys
  b.src.call [b.token,none] (some [none,some (.buffer (s.grant e).cap (s.initial e++ys.toArray))])
def loan :=
  let b := s.progress e ys
  b.src.call [b.token,none,none] (s.src.data[ys.length]?.map fun x=>[none,some b.token,some (.reference x)])
def filled (v : Value) :=
  let b := s.progress e ys
  b.src.call [b.token,v,none] (some [none,none,some (s.progress e (ys++[v])).token])
structure Step : Prop where
  next : f.next.runs (loan s e ys)
  cancel : f.cancel.runs (s.progress e ys).cancel
  put : ∀ v,ys.length<s.count → f.put.runs (filled s e ys v)
  close : (f.finish false).runs ((s.progress e ys).close false)
  done : ((s.progress e ys).close false).ok=decide (ys.length=s.count)
  early : (f.finish true).runs (partial_ s e ys)
theorem each (ok : (s.grant e).ok) (h : ys.length≤s.count) : Step f s e ys := by
  refine ⟨?_,f.cancel.executes _,?_,(f.finish false).executes _,s.closed e ys h,?_⟩
  · have eq : (s.progress e ys).next=loan s e ys := by unfold Builder.next;rw [s.original e ys h];rfl
    rw [←eq]; exact f.next.executes _
  · intro v live
    let b := (s.progress e ys).given v
    have capacity : b.dest.size<b.cap := s.capacity_ e ok ys live
    have tok : b.arrived.token=(s.progress e (ys++[v])).token := s.token e ys v
    have eq : b.put=filled s e ys v := by unfold Builder.put;rw [if_pos capacity,tok];rfl
    rw [←eq]; exact f.put.executes _
  · exact (f.finish true).executes (s.progress e ys)
end Build
theorem Family.build (f : Family lib t) (s : Start) (e : Bool) :
    (f.start e).runs (s.spec e) ∧ ((s.grant e).ok → s.progress e []=s.started e ∧
      ∀ ys : List Value,ys.length≤s.count → Build.Step f s e ys) :=
  ⟨(f.start e).executes _,fun ok=>⟨s.zero _,fun ys h=>Build.each f s e ys ok h⟩⟩

namespace Replace
open Transfer (Pair Slot)
variable (p : Pair) (ys : List Value)
def loan :=
  let slot := p.progress ys
  slot.call [slot.token,none,none,none] <| do
    let v ← p.source[ys.length]?
    let old ← p.slot.scan.unread[ys.length]?
    return [none,some slot.drop.token,some old,some (.reference v)]
def filled (x : Value) :=
  let slot := p.put_ ys x
  slot.call [slot.token,x,none] (some [none,none,some (p.progress (ys++[x])).token])
def final_ :=
  let slot := p.progress ys
  slot.call [slot.token,none] (some [none,some (p.result ys)]) slot.scan.size
structure Step : Prop where
  next : f.visit.runs (loan p ys)
  put : ∀ x,ys.length<p.source.size → f.write.runs (filled p ys x)
  close : f.settle.runs (final_ p ys)
theorem each (ok : p.valid) (h : ys.length≤p.source.size) : Step f p ys := by
  let slot := p.progress ys
  have next : slot.visit=loan p ys := by unfold Slot.visit slot;rw [p.next ys h,p.unread ys];rfl
  have settle : slot.close=final_ p ys := by unfold Slot.close slot;rw [p.final ok ys h];rfl
  refine ⟨by rw [←next];exact f.visit.executes _,?_,by rw [←settle];exact f.settle.executes _⟩
  intro v live
  have hole : (p.put_ ys v).scan.holes≠0 := Nat.succ_ne_zero _
  have wrote : (p.put_ ys v).put=filled p ys v := by unfold Slot.put;rw [if_neg hole,p.token ok ys live];rfl
  rw [←wrote]; exact f.write.executes _
end Replace
theorem Family.replacement (f : Family lib t) (p : Transfer.Pair) :
    f.replace.runs p.spec ∧ (p.valid → p.progress []=p.slot ∧
      ∀ ys : List Value,ys.length≤p.source.size → Replace.Step f p ys) :=
  ⟨f.replace.executes _,fun ok=>⟨p.zero,fun ys h=>Replace.each f p ys ok h⟩⟩
end Copying

end ViveProofs.Libraries.Authored
