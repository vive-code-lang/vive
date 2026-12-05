-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Roles.Table
import ViveProofs.Packages.Codec.Issued.Loader

namespace ViveProofs.Packages.Resolution.Roles
open Vive.Core

open Vive.Compiler.Package (Member Body retainedMember? admit admitSources link)
open Diagnostics.Editor (Returned)
open Codec (Image image)

def Supports (m : Member) : Prop :=
  match m.body with
  | some b => Concrete b.decl
  | none => m.signature.isMethod = false ∧ m.signature.floatFamily = false

def Offered (u : Image) := ∀ m ∈ u.members, Supports m

def Supplies (us : List Image) := ∀ u ∈ us, Offered u

private theorem marked (good : Concrete d) (private_ : Bool) : Concrete (Publication.mark private_ d) := by
  cases private_ <;> exact good

theorem issued (preserved : Codec.Issued.Preserves f)
    (run : admit identity modules deps old origins hidden f edits symbols = .ok p) : Offered p.image := by
  obtain ⟨_,_,_,_,_,_,_,read,_,_,ok,rows⟩ := Publication.admitted run
  intro m mem
  obtain ⟨r,declared,desc⟩ := rows.fromSource m mem
  obtain ⟨bare,family⟩ := Codec.Issued.checked (Codec.Issued.authored read) preserved ok declared
  unfold Supports
  rw [desc.body]
  exact marked ⟨separate bare,family⟩ _

theorem source (ok : Returned (admitSources r deps old overlay) u p v) : Offered p.product.image :=
  issued Codec.Issued.ordinary (Loader.admitted_product ok)

theorem wire (h : Offered u) : Offered (image u) := by
  intro _ mem
  obtain ⟨m,seen,rfl⟩ := List.mem_map.mp mem
  have ok := h m seen
  cases b : m.body <;> simp only [Supports,Codec.member,b,Option.map_some,Option.map_none] at ok ⊢ <;> exact ok

private theorem members (xs : List Member) (all : ∀ m ∈ xs, Supports m) (found : Member.retain? xs = some v) : Supports v := by
  cases xs with
  | nil => contradiction
  | cons m ms =>
    cases found
    change match (m::ms).findSome? (·.body) with
      | some b => Concrete b.decl
      | none => m.signature.isMethod = false ∧ m.signature.floatFamily = false
    cases e : (m::ms).findSome? (·.body) with
    | none =>
      have vacant : m.body = none := by cases h : m.body <;> simp_all
      simpa [Supports,vacant] using all m (.head _)
    | some b =>
      obtain ⟨f,mem,take_⟩ := List.exists_of_findSome?_eq_some e
      simpa [Supports,take_] using all f mem

private theorem retained (supplied : Supplies us) (ok : retainedMember? (Loaded.members us) n = some m) : Supports m := by
  refine members _ ?_ ok
  intro v mem
  obtain ⟨u,src,entry⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  exact supplied u src v entry

theorem linked (supplied : Supplies us) (ok : link us = .ok p) : CheckedForms p := by
  obtain ⟨u,pool,loaded⟩ := Loaded.linked ok
  intro q m
  rw [loaded.members] at m
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
  have keep := retained supplied ((Loaded.retained loaded.combined).mp ⟨mem,rfl⟩)
  unfold Supports at keep
  unfold Loaded.restored Loaded.opened
  cases b : v.body <;> rw [b] at keep
  · exact ⟨fun _ => keep.1,keep.2⟩
  · exact keep

theorem package (us : Supplies units) (ok : link units = .ok p)
    (lib : wanted = [] ∨ ViveProofs.Typing.Producer.Templates.Library)
    (built_ : KeyLower.ConcreteImage.build p name all wanted layout = .ok img)
    (checked_ : img.recheck = .ok g) : g.methods = [] :=
  recheck (linked us ok) lib built_ checked_

end ViveProofs.Packages.Resolution.Roles
