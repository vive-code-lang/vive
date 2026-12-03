-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Declarations
import ViveProofs.Effects.Package.Manifest.Observation

/-! Each manifest read identifies a returned payload, the parsed
    declarations and the transition of the module's catalog. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access Files Draft Incoming readInterface readUnit)
open Std (HashSet)

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M]

def base (identity name : String) : Interface := {package := identity,name,path := "vive.toml"}

structure Header where
  disk : String
  path : String
  text : String
  parsed : ParsedModule

def Header.read (o : Observation M) (r : Access M) (h : Header) :=
  o.Returns (r.read h.disk) (h.path,h.text) ∧ parseModule h.disk h.text .interface = .ok h.parsed

structure Start (o : Observation M) (r : Access M) (spec : ModuleSpec) (h : Option Header)
    (initial : Files) (draft : Draft) : Prop where
  selects : spec.interface = h.map Header.disk
  read : ∀ x, h = some x → x.read o r
  incorporates : Incorporates false (h.map Header.parsed) (base r.identity spec.name) draft.catalog
  files : draft.files = h.elim initial (fun x => initial.path r.root x.disk x.path)

theorem start {o : Observation M} (pass : o.Returns (readInterface r spec files) draft) :
    ∃ h, Start o r spec h files draft := by
  unfold readInterface at pass
  cases opt : spec.interface <;> rw [opt] at pass
  · cases o.returned pass
    exact ⟨none,opt,by simp,Catalog.Extends.refl _,rfl⟩
  rename_i file
  obtain ⟨⟨path,text⟩,got,pass⟩ := o.then_ pass
  obtain ⟨_,decl,pass⟩ := o.then_ pass
  cases o.returned pass
  obtain ⟨src,read,items⟩ := declaration (o.check decl)
  exact ⟨some ⟨file,path,text,src⟩,opt,fun _ eq => by cases eq; exact ⟨got,read⟩,items,rfl⟩

structure Event where
  path : String
  incoming : Incoming

abbrev Event.file (e : Event) := e.incoming.unit

def Acquired (o : Observation M) (r : Access M) (surface : Bool) (file : String) (e : Event) :=
  if surface then o.Returns (r.read file) (e.path,e.file.contents) ∧
    Parsed file e.path e.file.contents e.file.parsed e.file.framed
  else r.physical.text[file]! = (e.path,e.file.contents) ∧ e.file.parsed = none

structure Step (o : Observation M) (r : Access M) (mode : Bool) (file : String) (prior : Draft) (e : Event) (out : Draft) : Prop where
  fresh : file ∉ prior.files.disks
  acquired : Acquired o r mode file e
  checked : Addition prior.catalog file e.file.contents e.incoming
  result : out = ⟨e.incoming.catalog,(prior.files.path r.root file e.path).receive e.incoming⟩

theorem step {o : Observation M} (pass : o.Returns (readUnit r mode prior file) out) :
    ∃ e, Step o r mode file prior e out := by
  unfold readUnit at pass
  by_cases seen : prior.files.disks.contains file
  · rw [if_pos seen] at pass
    obtain ⟨_,bad,_⟩ := o.then_ pass
    exact (o.failed bad).elim
  rw [if_neg seen] at pass
  have fresh : file ∉ prior.files.disks := fun mem => seen (HashSet.mem_iff_contains.mp mem)
  obtain ⟨_,_,pass⟩ := o.then_ pass
  cases mode <;> simp only [Bool.false_eq_true,↓reduceIte] at pass
  · obtain ⟨⟨path,text⟩,read,pass⟩ := o.then_ pass
    obtain ⟨incoming,recv,pass⟩ := o.then_ pass
    cases o.returned recv
    exact ⟨⟨path,_⟩,fresh,⟨(o.returned read).symm,rfl⟩,core_file,o.returned pass⟩
  · obtain ⟨⟨path,text⟩,read,pass⟩ := o.then_ pass
    obtain ⟨incoming,recv,pass⟩ := o.then_ pass
    obtain ⟨parsed,add⟩ := surface_file (o.check recv)
    have content : incoming.unit.contents = text := add.contents
    rw [←content] at read parsed
    refine ⟨⟨path,incoming⟩,fresh,⟨read,parsed⟩,?_,o.returned pass⟩
    exact ⟨add.disk,add.address,rfl,add.incorporates⟩

end ViveProofs.Effects.Package.Manifest
