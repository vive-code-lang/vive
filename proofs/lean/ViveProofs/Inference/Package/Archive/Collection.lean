-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Archive.Step
import ViveProofs.Effects.Package.Collection

/-! Collection retains the incoming scheme table and adds exactly the
    public generic procedures in a source implementation. Their names
    are unique and their definitions share the same source document. -/

namespace ViveProofs.Inference.Package.Archive

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Interface SourceScheme)
open Vive.Core.Result (bind_ok)

def SelectedApart (body : Bool) (d e : Decl) :=
  Wanted body d → Wanted body e → d.name.text ≠ e.name.text

structure Installed (src : ParsedModule) (path : String) (body : Bool) (text : String)
    (ds : List Decl) (m out : Interface) : Prop where
  unique : ds.Pairwise (SelectedApart body)
  fresh : ∀ d ∈ ds, Wanted body d → d.name.text ∉ m.schemes
  available : ∀ d ∈ ds, Wanted body d → ∃ t, Posted src path body text d d.name.text t
  lookup : ∀ k t, out.schemes[k]? = some t ↔ m.schemes[k]? = some t ∨ ∃ d ∈ ds, Posted src path body text d k t

theorem Installed.kept {k : String} (h : Installed src path body text ds m out) (old : m.schemes[k]? = some t) :
    out.schemes[k]? = some t := (h.lookup ..).mpr (.inl old)

theorem Installed.issued (h : Installed src path body text ds m out) (mem : d ∈ ds) (want : Wanted body d) :
    ∃ t, Payload path (Authoring.Document.ofString text) src d t ∧ out.schemes[d.name.text]? = some t := by
  obtain ⟨t,posted⟩ := h.available d mem want
  exact ⟨t,posted.2.2,(h.lookup ..).mpr (.inr ⟨d,mem,posted⟩)⟩

private theorem Update.cons (h : Update src path body text s d z) (rest : Installed src path body text ds z.1 out) :
    Installed src path body text (d::ds) s.1 out := by
  have both : ∀ e ∈ ds, SelectedApart body d e := by
    intro e seen want first eq
    have absent := rest.fresh e seen first
    cases h with
    | keep no => exact no want
    | publish _ _ _ _ table => simp [table,eq] at absent
  refine ⟨.cons both rest.unique,?_,?_,?_⟩
  · intro e seen want
    rcases List.mem_cons.mp seen with rfl | mem
    · cases h with
      | keep no => contradiction
      | publish _ _ _ fresh => exact fresh
    have absent := rest.fresh e mem want
    cases h with
    | keep _ table => rwa [table] at absent
    | publish _ _ _ _ table =>
      rw [table,Std.HashMap.mem_insert] at absent
      exact (not_or.mp absent).2
  · intro e seen want
    rcases List.mem_cons.mp seen with rfl | mem
    · exact h.available want
    · exact rest.available _ mem want
  · intro k t
    rw [rest.lookup,h.lookup]
    simp [or_assoc]

private theorem declarations {ds : List Decl}
    (h : ds.foldlM (Interface.collectDeclaration src path body text) s = .ok z) (cache : Cached text s) :
    Installed src path body text ds s.1 z.1 := by
  induction ds generalizing s with
  | nil => cases h;exact ⟨.nil,by simp,by simp,by simp⟩
  | cons d ds ih =>
    obtain ⟨_,read,more⟩ := bind_ok h
    have first := read_step read cache
    exact first.cons (ih more (first.cached cache))

private theorem imported (h : Interface.collectImport p m i = .ok n) : n.schemes = m.schemes := by
  unfold Interface.collectImport at h
  obtain ⟨_,_,ok⟩ := bind_ok h
  cases Except.ok.inj ok
  rfl

private theorem imports {is : List ImportDecl} (h : is.foldlM (Interface.collectImport p) m = .ok n) :
    n.schemes = m.schemes := by
  induction is generalizing m with
  | nil => cases h; rfl
  | cons i is ih =>
    obtain ⟨_,read,more⟩ := bind_ok h
    exact (ih more).trans (imported read)

theorem collected (ok : Interface.collect m src path body text = .ok out) :
    Installed src path body text src.declarations.toList m out := by
  obtain ⟨_,mid,doc,load,read⟩ := Effects.Package.Collection.stages ok
  rw [←Array.foldlM_toList] at load read
  obtain ⟨unique,fresh,ready,exact_⟩ := declarations read (by simp [Cached])
  rw [imports load] at fresh exact_
  exact ⟨unique,fresh,ready,exact_⟩

end ViveProofs.Inference.Package.Archive
