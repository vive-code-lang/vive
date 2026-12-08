-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Foreign.Contract
import ViveProofs.Renderer.Views.Group.Projection

/-! The parsed C adapter supplies the same words and nonempty view
    locations as the source call. A null pointer is admissible
    for an empty view. Mutable ranges coincide at each coordinate. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Reference
open Native.ViewC.Foreign (Catalog Adapter Direct Covers profile supported)
open Core.Native.ScalarC.Hosted (Port ports positions Writes produce)
open C.Views.Foreign (Handler Input Output normalize canonical)
open FrameOccupancy.Composition (Inputs)
variable {reg : Catalog} {p : Checked} {ds texts : List String} {q : CheckedProc} {sym : String}
variable {args : Slots} {values : C.Views.Slots} {m : Memory} {i : Nat}

open Native.ViewC.Foreign (encode request)

private theorem descriptor (enc : Encodes d v) : encode (.byteView v) = some (normalize (.view d)) := by
  obtain ⟨ptr,n⟩ := d
  have size : v.length.toUInt64 = n := by rw [←enc.length]; simp
  obtain ⟨r,start,len,rfl⟩ := enc.stored
  change len.toUInt64 = n at size
  obtain data | ⟨_,zero⟩ := enc.location
  · change ptr = some ⟨r,start⟩ at data
    simp [encode,ByteRegion.stored?,size,data]
  · change len = 0 at zero
    have eq : n = 0 := by rw [←size,zero]; rfl
    simp [encode,ByteRegion.stored?,normalize,eq,zero]

private theorem stored (h : args[i]! = some v) : args[i]? = some (some v) := by
  rw [CallInventory.value_eq_join] at h
  cases val : args[i]? <;> simp_all

variable (a : Adapter reg ds p texts q sym)
  (sup : Inputs p.records q.decl args) (held : Storage a.handler.params.length m args values)
include sup held

theorem argument (pos : (ports q.decl)[i]? = some port) (use_ : port.initial) :
    ∃ v u, args[i]?.join = some v ∧ values[i]?.join = some u ∧ encode v = some (normalize u) := by
  simp only [ports,List.getElem?_map] at pos
  obtain ⟨slot,found,rfl⟩ := Option.map_eq_some'.mp pos
  have ok := List.all_eq_true.mp a.direct.1 slot (List.mem_of_getElem? found)
  simp only [supported,Bool.or_eq_true,beq_iff_eq,Bool.and_assoc,Bool.and_eq_true] at ok
  cases ok with
  | inl word =>
    obtain ⟨v,source,shape⟩ := sup.stored i slot found use_
    rw [word] at shape
    cases shape
    have target := held.atWord (stored source)
    exact ⟨_,_,by rw [←CallInventory.value_eq_join]; exact source,by rw [target]; rfl,rfl⟩
  | inr view =>
    obtain ⟨v,source⟩ := sup.views i slot found use_ view.1
    obtain ⟨u,target,shape⟩ := held.has (stored source)
    cases shape with
    | view enc _ =>
      refine ⟨_,_,?_,?_,descriptor enc⟩
      · rwa [CallInventory.value_eq_join] at source
      · rw [target]; rfl

theorem ready : a.handler.ready values := by
  intro j hj
  obtain ⟨v,mem,some_⟩ := List.mem_filterMap.mp hj
  rw [a.fit.2.1] at mem
  change v = some j at some_
  rw [some_] at mem
  obtain ⟨port,pos,use_⟩ := Hosted.needed mem
  obtain ⟨_,_,_,hi,_⟩ := argument a sup held pos use_
  rw [hi]
  rfl

theorem captured : canonical (a.handler.inputs values m.regions) = request (profile q.decl) args m := by
  have cells : ((positions (ports q.decl)).map fun r => (r.bind (fun j => values[j]?.join)).map normalize) =
      ((positions (ports q.decl)).map fun r => r.bind (fun j => args[j]?.join.bind encode)) := by
    apply List.map_congr_left
    intro r mem
    cases r with
    | none => rfl
    | some j =>
      obtain ⟨port,pos,use_⟩ := Hosted.needed mem
      obtain ⟨v,u,src,tgt,eq⟩ := argument a sup held pos use_
      change values[j]?.join.map normalize = args[j]?.join.bind encode
      rw [src,tgt]
      exact eq.symm
  simp only [canonical,Handler.inputs,request,a.fit.2.1,profile,List.map_toArray,List.map_map,Function.comp_def,cells]

omit sup in
theorem permissions : Group.Within (Native.ViewC.Foreign.permitted (profile q.decl) args)
    (footprint a.handler.params values) := by
  rintro r k ⟨i,v,pos,read_,area⟩
  rw [←a.fit.1,List.getElem?_map] at pos
  obtain ⟨x,here,ty⟩ := Option.map_eq_some'.mp pos
  obtain ⟨u,target,h⟩ := held.has read_
  cases h with
  | view enc _ => exact ⟨i,_,by simpa [here] using ty,target,encoded enc area⟩

end ViveProofs.Renderer.Views.Foreign
