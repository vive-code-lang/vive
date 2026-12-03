-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Qualifiers.Closure
import ViveProofs.Effects.Package.Claims.Issued

/-! A public alias in an acquired file is both a logical request and
    a concrete claim under its registered module's namespace. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
open Claims (Claim Implements)
open Manifest (Bundle Captured)
open Std (HashMap)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def Source (b : Bundle) (file : InputFile) (d : Decl) :=
  ∃ e ∈ b.events, e.file = file ∧ ∃ u, file.parsed = some u ∧ Collection.SourceAlias true u d

structure Request (s : Scope) (i : Inputs) (b : Bundle) (c : Claim) (r : ForwardTarget) (base out : Member) : Prop where
  closed : Closed s b.catalog c.owner
  claim : Implements i c
  member : c.owner.members[c.decl.name.text]? = some out
  logical : Destination s b.catalog c.decl r
  resolved : Resolves s r.owner r.callee base
  projection : Projection s b.catalog c.decl r base out

theorem request (cap : Captured o pkg ordinary specs docs trace i) (here : b ∈ trace.bundles) (src : Source b file d) :
    ∃ m r base out, Request trace.scope i b ⟨m,file,d⟩ r base out := by
  obtain ⟨e,ev,rfl,u,read,decl⟩ := src
  obtain ⟨owner,_,_,_,close_,lookup⟩ := cap.module_ here
  have directory := cap.catalog.admitted _ here
  rw [←directory.owner ev] at lookup
  have includes := directory.includes (.source ev read)
  obtain ⟨_,shape⟩ := includes.request decl
  have absent : b.catalog.members[d.name.text]? = none := congrArg Prod.fst shape
  have held : b.catalog.forwards[d.name.text]? = some d := congrArg Prod.snd shape
  obtain ⟨out,success⟩ := close_.ready d.name.text (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,held])
  have published := (close_.member _ _).mpr success
  cases success with
  | member hit => rw [absent] at hit; cases hit
  | alias _ sel edge route adapt =>
    cases Option.some.inj (held.symm.trans sel)
    obtain ⟨f,t,val,body,_⟩ := reference edge
    have defined := Claims.target_defined ⟨f,t,_,val,body,rfl⟩
    have present : d.name.text ∈ owner.members := by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,published]
    exact ⟨owner,_,_,out,close_,⟨cap.file_iff.mpr ⟨b,here,e,ev,rfl⟩,lookup,u,read,decl.1,present,defined⟩,
      published,edge,route,adapt⟩

theorem Source.public (src : Source b file d) : d.isPublic ∧ ∃ f, d.value = .function f ∧ f.typeParameters = #[] := by
  obtain ⟨_,_,_,_,_,_,f,val,pub,_⟩ := src
  simp [Collection.concrete] at pub
  exact ⟨pub.1,f,val,pub.2⟩

end ViveProofs.Effects.Package.Qualifiers
