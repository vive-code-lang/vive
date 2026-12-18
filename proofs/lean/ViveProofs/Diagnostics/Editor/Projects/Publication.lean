-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Documents

/-! An installed project image comes from a decoded archive or a checked source product and its associated documents. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Vive.Compiler.Package (SourceRequest Admitted admitSources)
open _root_.System (FilePath)
open Returned
open Packages.Loader (Overlay)

def request (spec : PackageInput) (deps : List PackageImage) : SourceRequest :=
  {spec.request with logicalImports := some (deps.flatMap (·.api)),
                     templateBindings := some (deps.flatMap (·.templateBindings)), templateImports := some (deps.flatMap (·.templates))}

def prior (old : Option PackageImage) := ((old.bind (·.admitted)).map (·.product.cache)).getD []

def admit (spec : PackageInput) (deps : List PackageImage) (old : Option PackageImage) (files : Overlay) :=
  admitSources (request spec deps) (deps.map (·.unit)) (prior old) (some files)

/-- A compiler product and the manifest, imported units, previous
    admission cache, and text overlay that jointly produced it. -/
structure Built (spec : PackageInput) (img : PackageImage) (a : Admitted) where
  deps : List PackageImage
  old : Option PackageImage
  files : Overlay
  start : IO.RealWorld
  middle : IO.RealWorld
  stop : IO.RealWorld
  manifest : spec.archive = none
  previous : Saved old
  product : Returned (admit spec deps old files) start a middle
  documents : Returned (forIn a.paths ({} : Map) (capture (request spec deps) files old)) middle img.docs stop
  catalog : img.symbols = (Project.catalog a img.docs).1
  privateIds : img.privateIds = Vive.Compiler.Package.privateNames a.product.image.members
  unit : img.unit = a.product.image
  source : img.admitted = some a

theorem Built.files_read (h : Built spec img a) : Ready img.docs ∧ Complete (request spec h.deps) a.paths h.files img.docs :=
  collected h.previous h.documents

inductive Publication (spec : PackageInput) (img : PackageImage) : Prop
  | archive (from_ : spec.archive = some json) (read : Lean.fromJson? json = .ok img.unit)
      (absent : img.admitted = none) (empty : img.docs = {})
  | source (created : Built spec img a)

theorem Publication.documents (h : Publication spec img) : Ready img.docs := by
  cases h with
  | archive _ _ _ empty => simp [empty,Ready]
  | source built => exact built.files_read.1

theorem Publication.built (p : Publication spec img) (src : img.admitted = some a) : Nonempty (Built spec img a) := by
  cases p with
  | archive _ _ none_ _ => cases none_.symm.trans src
  | source built => cases Option.some.inj (built.source.symm.trans src); exact ⟨built⟩

private theorem accepted {p : Prop} [Decidable p] {check : Except String α} {next : IO β}
    (ok : Returned (if p then discard (IO.ofExcept check) >>= fun _ => next else next) u img v) :
    (p → check.isOk) ∧ Returned next u img v := by
  split at ok
  · cases check with
    | ok _ => exact ⟨fun _ => rfl,ok⟩
    | error _ => contradiction
  · exact ⟨fun h => by contradiction,ok⟩

theorem published (known : Saved old) (ok : Returned (Project.check spec deps old texts) u img v) : Publication spec img := by
  unfold Project.check at ok
  cases ar : spec.archive <;> rw [ar] at ok
  · simp only [proceed] at ok
    obtain ⟨_,ok⟩ := accepted ok
    obtain ⟨loaded,step,readFiles,ok⟩ := then_.mp ok
    obtain ⟨a,mid,checked,ok⟩ := then_.mp ok
    have run : Returned (admit spec deps old texts) u a mid :=
      then_.mpr ⟨loaded,step,readFiles,checked⟩
    obtain ⟨docs,stop,read,ok⟩ := then_.mp ok
    cases (given.mp ok).1
    exact .source ⟨deps,old,texts,u,mid,stop,ar,known,run,read,rfl,rfl,rfl,rfl⟩
  · obtain ⟨unit,read,ok⟩ := before.mp ok
    obtain ⟨_,_,ok⟩ := before.mp ok
    obtain ⟨_,_,ok⟩ := before.mp ok
    cases (given.mp ok).1
    exact .archive ar (Result.of_mapError read) rfl rfl

end Projects

end ViveProofs.Diagnostics.Editor
