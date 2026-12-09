-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Body
import ViveProofs.Inference.Package.Workers.Placement

/-! Shared public value contracts from acquired header and implementation files
    to checked rows. The original implementation supplies the lexical task
    scopes, and the shared header supplies the callable grant. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Manifest (Bundle Observation Captured From)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

structure Shared (b : Bundle) (hdr : Decl) (f : FunctionDecl) (file : InputFile) (d : Decl)
    (lim : Option (Array Token)) (raw : FunctionBody) : Prop where
  declaration : ∃ u, From b false u ∧ hdr ∈ u.declarations
  contract : hdr.value = .function f
  public : hdr.isPublic
  ground : f.typeParameters = #[]
  event : ∃ e ∈ b.events, e.file = file
  source : ∃ u, file.parsed = some u ∧ d ∈ u.declarations
  label : d.name.text = hdr.name.text
  spelling : Spelling d lim raw

theorem supplied (cap : Captured o pkg ordinary specs docs trace i) (mem : b ∈ trace.bundles)
    (pair : Shared b hdr f file d lim raw) :
    ∃ owner result, f.result = some result ∧ Body i ⟨owner,file,d⟩ (Collection.header hdr f result) lim raw := by
  obtain ⟨u,from_,dis⟩ := pair.declaration
  have input_ := (cap.catalog.admitted _ mem).includes from_
  have candidate : Collection.concrete false hdr f := by simp [Collection.concrete,pair.ground]
  have shape := input_.shape _ dis
  simp only [Collection.Shape,pair.contract] at shape
  have signature : f.body = .signature := (shape candidate).1.resolve_left (by decide)
  obtain ⟨r,val,_,_,entry⟩ := input_.authored dis pair.contract candidate (by simp [Collection.alias,signature])
  have present : b.catalog.members[hdr.name.text]? = some (Collection.header hdr f r) := congrArg Prod.fst entry
  obtain ⟨owner,_,_,_,closed,found⟩ := cap.module_ mem
  have selected := (closed.member _ _).mpr (.member present)
  rw [←pair.label] at selected
  obtain ⟨e,ev,rfl⟩ := pair.event
  rw [←(cap.catalog.admitted _ mem).owner ev] at found
  exact ⟨owner,r,val,cap.file_iff.mpr ⟨b,mem,e,ev,rfl⟩,found,pair.source,pair.public,selected,pair.spelling⟩

theorem checked_pair (cap : Captured o pkg ordinary specs docs trace i) (pass : Preparation.Run i provider keep deps t out)
    (mem : b ∈ trace.bundles) (pair : Shared b hdr f file d lim raw) :
    ∃ owner ret p row, f.result = some ret ∧ t.checked.pipeline = some p ∧
      Realized p.checked ⟨owner,file,d⟩ (Collection.header hdr f ret) lim raw row := by
  obtain ⟨owner,ret,val,src⟩ := supplied cap mem pair
  obtain ⟨p,row,pipe,res⟩ := realized cap pass src
  exact ⟨owner,ret,p,row,val,pipe,res⟩

def Supports (out : Prepared) (hdr : Decl) (f : FunctionDecl) (file : InputFile) (d : Decl)
    (lim : Option (Array Token)) (raw : FunctionBody) :=
  ∃ owner ret idx m row, f.result = some ret ∧ out.index? = some idx ∧ idx.functions = m.functions ∧
    idx.types = m.types ∧ Realized m ⟨owner,file,d⟩ (Collection.header hdr f ret) lim raw row

theorem retained_pair (cap : Captured o pkg ordinary specs docs trace i) (run : prepare i provider true deps = .ok out)
    (mem : b ∈ trace.bundles) (pair : Shared b hdr f file d lim raw) : Supports out hdr f file d lim raw := by
  obtain ⟨t,pass⟩ := Preparation.stages run
  obtain ⟨owner,ret,p,row,val,pipe,res⟩ := checked_pair cap pass mem pair
  obtain ⟨_,_,env⟩ := pass.pipeline pipe
  have made := pass.materialize
  rw [pipe] at made
  obtain ⟨idx,keep,_,types,rows⟩ := Inference.Package.Workers.retained made
  exact ⟨owner,ret,idx,p.checked,row,val,pass.index.trans keep,rows,types.trans env,res⟩

/-- Every matching shared signature and separate implementation in the
    acquired files contributes its checked grant and implementation limit. -/
theorem input_pairs (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay templates) inputs)
    (run : prepare inputs provider true deps = .ok out) :
    ∃ trace, Manifest.Opened Manifest.runtime dir pkg specs choices overlay trace.access templates trace.deps ∧
      Captured Manifest.runtime pkg ordinary specs docs trace inputs ∧
      ∀ b ∈ trace.bundles, ∀ hdr f file d lim raw, Shared b hdr f file d lim raw → Supports out hdr f file d lim raw := by
  obtain ⟨trace,begin_,cap⟩ := Manifest.input_files read
  exact ⟨trace,begin_,cap,fun _ mem _ _ _ _ _ _ pair => retained_pair cap run mem pair⟩

end ViveProofs.Effects.Package.Claims
