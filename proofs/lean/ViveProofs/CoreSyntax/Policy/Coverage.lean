-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Resolve
import ViveProofs.CoreSyntax.Types.Expression

/-! A permitted effect has the same label and input index as
    its bound. Its resource path may extend the named path with
    additional field projections. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Slot Record)
open Vive.Core.Effects (Permit Event Identity resolve)
open Types (Each)

def Covers (b : Bound) (e : Event) :=
  e.label = b.1 ∧ ∃ path, e.resource = .input b.2.1 path ∧ b.2.2 <+: path

theorem covers_iff {b : Bound} {e : Event} :
    (match e.resource with
      | .input i fields => e.label == b.1 && i == b.2.1 && b.2.2.isPrefixOf fields
      | _ => false) = true ↔ Covers b e := by
  unfold Covers
  cases e.resource <;> simp [and_assoc]

theorem Covers.descendant (h : Covers b e) : ∃ rest, e.resource = .input b.2.1 (b.2.2 ++ rest) := by
  obtain ⟨_,_,eq,suffix,rfl⟩ := h
  exact ⟨suffix,eq⟩

def Within (bs : List Bound) (e : Event) := ∃ b ∈ bs, Covers b e

def Confined (bs : List Bound) (events : List Event) := ∀ e ∈ events, Within bs e

abbrev Contextual (rs : List Record) (args : List Slot) := Each (Resolved rs args)

theorem bounds_iff : ps.mapM (resolve rs args) = .ok bs ↔ Contextual rs args ps bs := by
  rw [Types.each_iff]
  exact ⟨fun h => h.imp (fun _ _ _ => resolve_iff.mp),fun h => h.imp (fun _ _ _ => resolve_iff.mpr)⟩

def Covered (rs : List Record) (args : List Slot) (permissions : List Permit) (event : Event) :=
  ∃ p ∈ permissions, ∃ slot path t suffix, args[p.slot]? = some slot ∧ slot.live = true ∧
    Path rs slot.ty p.fields path t ∧ event.label = p.effect ∧ event.resource = .input p.slot (path ++ suffix)

theorem covered_iff (ok : Contextual rs args ps bs) : Within bs e ↔ Covered rs args ps e := by
  constructor
  · rintro ⟨b,mem,c⟩
    obtain ⟨p,found,slot,i,live,path,ty,route,rfl⟩ := ok.right mem
    obtain ⟨suffix,eq⟩ := c.descendant
    exact ⟨p,found,slot,path,ty,suffix,i,live,route,c.1,eq⟩
  · rintro ⟨p,mem,slot,path,ty,suffix,i,live,route,label,resource⟩
    obtain ⟨b,member,selected⟩ := ok.left mem
    have wanted : Resolved rs args p (p.effect,p.slot,path) := ⟨slot,i,live,path,ty,route,rfl⟩
    cases Except.ok.inj ((resolve_iff.mpr selected).symm.trans (resolve_iff.mpr wanted))
    exact ⟨_,member,label,_,resource,suffix,rfl⟩

theorem Covered.root (h : Covered rs args ps e) :
    ∃ permit ∈ ps, permit.effect = e.label ∧ ∃ path, e.resource = .input permit.slot path := by
  obtain ⟨p,mem,_,_,_,_,_,_,_,label,root⟩ := h
  exact ⟨p,mem,label.symm,_,root⟩

theorem Covered.identified (h : Covered rs args ps e) : e.resource ≠ .unknown := by
  obtain ⟨_,_,_,_,eq⟩ := h.root
  rw [eq]; simp

end ViveProofs.CoreSyntax.Policy
