-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Header
import ViveProofs.CoreSyntax.Physical.Maps.Instances

/-! Each specialization carries its concrete byte layouts and
    the same lexical mapper, capture, reversal and visibility. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (LayoutSet Line)
open Vive.Core.Syntax (MapHeader RawProc)
open Header (bind_iff)

def Expansion (sets : List LayoutSet) (ln : Line) (hidden : Bool) (args : List String) (out : List RawProc) :=
  ∃ h vs, HeaderForm args h ∧ Instances sets h.name h.src h.dst vs ∧ out = vs.map (h.worker ln hidden)

theorem expand_iff : RawProc.expandMap sets ln hidden args = .ok group ↔ Expansion sets ln hidden args group := by
  simp only [RawProc.expandMap,Expansion,bind_iff,pure,Except.pure,Except.ok.injEq,header_iff,instances_iff]
  constructor
  · rintro ⟨h,hd,vs,ok,rfl⟩; exact ⟨h,vs,hd,ok,rfl⟩
  · rintro ⟨h,vs,hd,ok,rfl⟩; exact ⟨h,hd,vs,ok,rfl⟩

theorem Expansion.count (exp : Expansion sets ln hidden args group) :
    ∃ h ps, HeaderForm args h ∧ Params sets [] [h.src,h.dst] ps ∧ group.length = Maps.count ps := by
  obtain ⟨h,vs,tag,all,rfl⟩ := exp
  obtain ⟨ps,params,n⟩ := all.count
  exact ⟨h,ps,tag,params,by simpa using n⟩

theorem Expansion.nonempty (exp : Expansion sets ln hidden args group) (declared : Domains sets) : group ≠ [] := by
  obtain ⟨_,_,_,all,rfl⟩ := exp
  simpa using all.nonempty declared

theorem Expansion.worker (exp : Expansion sets ln hidden args group) (m : raw ∈ group) :
    ∃ header dims assigned, HeaderForm args header ∧ Params sets [] [header.src,header.dst] dims ∧
      Types.Each Selects dims assigned.reverse ∧ ∃ variant, Variant header.name header.src header.dst assigned variant ∧
        raw = header.worker ln hidden variant := by
  obtain ⟨h,vs,form,⟨ps,params,all⟩,rfl⟩ := exp
  obtain ⟨v,pos,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,chosen,ok⟩ := all.right pos
  exact ⟨h,ps,c,form,params,grid_iff.mp chosen,v,ok,rfl⟩

def Shape (ws : List String) :=
  ∃ h, HeaderForm ws h ∧ ValidTemplate h.name ∧ Operand h.src ∧ Operand h.dst

theorem Expansion.shape (exp : Expansion sets ln hidden args group) (declared : Domains sets) : Shape args :=
  let ⟨h,_,k,inst,_⟩ := exp
  ⟨h,k,inst.lexical declared⟩

end ViveProofs.CoreSyntax.Physical.Maps
