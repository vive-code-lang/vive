-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Chosen

/-! For every public symbol with a body in the output of the
    forwarding pass, one of its declarations explicitly supplies
    the logical grant. This also holds for same-named input rows. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Resolve (forwardedDecl)
open Physical (Present)

def Grounded (s : Scope) (units : Forwarding.Units) := ∀ p d fn toks, Present units p d → d.value = .function fn →
  Promise s d.name.text toks → Witness units d.name.text toks

private theorem before (b : Physical.Batch s hdr us ds st ys) (mem : Present ys p d) :
    ∃ original, Present us p original ∧ forwardedDecl st original = d := by
  obtain ⟨u,unit,decl⟩ := mem
  rw [b.installed] at unit
  obtain ⟨⟨q,v⟩,seen,made⟩ := Array.mem_map.mp unit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj made
  obtain ⟨x,hit,eq⟩ := Array.mem_map.mp decl
  exact ⟨x,⟨v,seen,hit⟩,eq⟩

theorem batch (explicit_ : ExplicitUnits s us) (coh : Coherent s) (run : Physical.Batch s hdr us ds st ys) : Grounded s ys := by
  intro p d f toks mem val claim
  obtain ⟨src,found,rfl⟩ := before run mem
  have addr : (forwardedDecl st src).name = src.name := by unfold forwardedDecl; split <;> rfl
  rw [addr] at claim ⊢
  have exists_ : InFile us src.name.text := ⟨p,src,found,rfl⟩
  cases hit : st.resolved[src.name.text]? with
  | some fn => exact chosen explicit_ coh run claim exists_ (run.memo.1 _ _ hit)
  | none =>
    simp only [forwardedDecl,hit] at val mem
    obtain ⟨orig,kind⟩ := explicit_ _ _ _ _ found val claim
    cases orig with
    | declared equal_ _ => exact ⟨p,src,f,mem,rfl,val,kind,equal_⟩
    | inherited body _ _ =>
      have req := Physical.request found ⟨f,_,_,val,body,rfl⟩
      have seen : src.name.text ∈ Physical.names us := Array.mem_map.mpr ⟨_,req,rfl⟩
      obtain ⟨_,read,_⟩ := run.memo.2 _ seen
      exact chosen explicit_ coh run claim exists_ read

theorem grounded (source_ : ExplicitUnits s us) (coh : Coherent s) (fw : resolveForwards us s contracts = .ok ys) :
    Grounded s ys := by
  by_cases none_ : Forwarding.requests us = #[]
  · rw [Physical.empty none_] at fw
    cases fw
    intro p d f toks mem val claim
    obtain ⟨orig,kind⟩ := source_ _ _ _ _ mem val claim
    cases orig with
    | declared same _ => exact ⟨p,d,f,mem,rfl,val,kind,same⟩
    | inherited body _ _ =>
      have req := Physical.request mem ⟨f,_,_,val,body,rfl⟩
      simp [none_] at req
  obtain ⟨_,_,run⟩ := (Physical.nonempty_iff none_).mp fw
  exact batch source_ coh run

end ViveProofs.Effects.Package.Grants
