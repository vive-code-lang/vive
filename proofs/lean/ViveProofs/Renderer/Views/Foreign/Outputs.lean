-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Foreign.Inputs

/-! Every output assignment reads its own supplied stage on the
    canonical exit. Other fields retain the captured descriptors
    and words in the new heap. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Reference
open Native.ViewC.Foreign (Catalog Adapter Direct Covers profile supported)
open Core.Native.ScalarC.Hosted (Port ports positions Writes produce)
open C.Views.Foreign (Handler Input Output normalize canonical)
open FrameOccupancy.Composition (Inputs)
variable {reg : Catalog} {p : Checked} {ds texts : List String} {q : CheckedProc} {sym : String}
variable {args : Slots} {values : C.Views.Slots} {m : Memory} {i : Nat}

variable (a : Adapter reg ds p texts q sym) {r : C.Scalar.Foreign.Reply}

abbrev answer (q : CheckedProc) (args : Slots) := produce (ports q.decl) args

theorem arity : q.decl.args.length = a.handler.params.length := a.endpoint.arity

theorem valid (sent : Writes (ports q.decl) r) : a.handler.valid r := by
  intro pair mem
  obtain ⟨same,h⟩ := (Hosted.copies a.fit.2 r.ok).1 pair mem
  cases pos : (ports q.decl)[pair.1]? <;> simp [profile,pos] at h
  rw [←same]
  exact sent _ _ pos h

theorem written (pos : (ports q.decl)[i]? = some port) :
    (a.handler.updated values r)[i]! =
      if port.write r.ok then (r.get i).map C.Views.Value.word else values[i]! := by
  have inside : i < a.handler.params.length := by
    rw [←arity a,←Hosted.length_ports]
    exact (List.getElem?_eq_some_iff.mp pos).1
  have copy := (Hosted.copies a.fit.2 r.ok).2 (port,i) (List.mem_zipIdx_iff_getElem?.mpr pos)
  simp only [Handler.updated,getElem!_pos,Array.size_ofFn,inside,Array.getElem_ofFn,copy]
  cases port.write r.ok <;> rfl

include a in
theorem parameters (prepared : Inputs p.records q.decl args) (sent : Writes (ports q.decl) r) :
    Typed.Parameters p.records q.decl (q.decl.liveOnExit r.ok) (answer q args r) := by
  intro j s pos
  let port := Port.of q.decl s
  have actual : (ports q.decl)[j]? = some port := Hosted.port_find pos
  have eq := Hosted.produced_at (s := args) (reply := r) actual
  have flag : q.decl.liveOnExit r.ok s = port.live r.ok := (Hosted.port_live ..).symm
  rw [eq,flag]
  cases alive : port.live r.ok
  · exact .vacant
  cases input : port.initial
  · have can : port.write r.ok := by simp [Port.write,input,alive]
    obtain ⟨x,get⟩ := Option.isSome_iff_exists.mp (sent j port actual can)
    have type := stage a.direct s (List.mem_of_getElem? pos) input
    rw [get,type]
    exact .live .word
  · obtain ⟨v,get,shape⟩ := prepared.stored j s pos input
    rw [get]
    exact .live shape

theorem updated (st : Storage a.handler.params.length m args values) :
    Storage a.handler.params.length m (answer q args r) (a.handler.updated values r) := by
  have len : (answer q args r).size = a.handler.params.length := by
    simpa [answer,produce] using arity a
  have length : (a.handler.updated values r).size = a.handler.params.length := Array.size_ofFn
  refine ⟨len,length,?_⟩
  intro i v present _
  obtain ⟨ix,elem⟩ := Array.getElem?_eq_some_iff.mp present
  have jx : i < (a.handler.updated values r).size := length.symm ▸ (len ▸ ix)
  have k : i < (ports q.decl).length := by simpa [answer,produce] using ix
  let port := (ports q.decl)[i]
  have pos : (ports q.decl)[i]? = some port := List.getElem?_eq_getElem k
  have eq := Hosted.produced_at (s := args) (reply := r) pos
  rw [getElem!_pos (answer q args r) i ix,elem] at eq
  have c := written (values := values) (r := r) a pos
  rw [Array.getElem?_eq_getElem jx,←getElem!_pos (a.handler.updated values r) i jx,c]
  cases ok : port.live r.ok <;> simp only [ok,Bool.false_eq_true,↓reduceIte] at eq
  · contradiction
  cases use_ : port.initial <;> simp only [use_,Bool.false_eq_true,↓reduceIte] at eq
  · obtain ⟨x,get,rfl⟩ := Option.map_eq_some'.mp eq.symm
    exact ⟨.word x,by simp [Port.write,use_,ok,get],.word⟩
  · have ia : i < args.size := st.width.symm ▸ (len ▸ ix)
    have ic : i < values.size := st.size.symm ▸ (len ▸ ix)
    have src : args[i]? = some (some v) := by rw [Array.getElem?_eq_getElem ia,←getElem!_pos args i ia,←eq]
    obtain ⟨u,read_,h⟩ := st.has src
    exact ⟨u,by simpa [Port.write,use_,getElem!_pos,ic] using read_,h⟩

end ViveProofs.Renderer.Views.Foreign
