-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Frame
import ViveProofs.Effects.Package.Manifest.Issued
import ViveProofs.Parser.Modules.Implementation

/-! A successful ordinary or mixed file contributes exactly its
    collected procedure entries. Physical metadata keeps the same
    callable catalog and filename. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (signature Incoming core mixed surface nominals)
open Catalog (Extends)
open Collection (Collected Includes)
open Vive.Core.Result (bind_ok)

def contributions (body : Bool) (u : Option ParsedModule) := u.toList.flatMap (Collection.entries body)

def typeContributions (src : Option ParsedModule) := src.toList.flatMap Catalog.definitions

def Incorporates (body : Bool) (src : Option ParsedModule) (m out : Interface) :=
  match src with
  | none => Extends m [] out
  | some u => Collected body u m out

theorem Incorporates.catalog (h : Incorporates body src m out) : Extends m (contributions body src) out (typeContributions src) := by
  cases src
  · exact h
  · simpa [contributions,typeContributions] using (show Collected _ _ _ _ from h).catalog

theorem Incorporates.includes (h : Incorporates body src m out) (eq : src = some parsed) : Includes body parsed out := by
  subst src
  exact Collection.Collected.includes h

theorem Incorporates.last (h : Incorporates body src m mid) (add : Extends mid [] out) : Incorporates body src m out := by
  cases src
  · exact (show Extends m [] mid from h).append add
  · obtain ⟨named,shape,items⟩ := h
    exact ⟨named,shape,by simpa using items.append add⟩

theorem declaration (ok : signature base file text = .ok out) :
    ∃ u, parseModule file text .interface = .ok u ∧ Collected false u base out := by
  unfold signature at ok
  obtain ⟨u,source,ok⟩ := bind_ok ok
  obtain ⟨name,shape,directory⟩ := Collection.collected ok
  have init : Extends base [] {base with path := file} := Catalog.untouched rfl rfl (fun _ => rfl) id
  exact ⟨u,source,name,shape,init.append directory⟩

structure Addition (base : Interface) (name text : String) (recv : Incoming) : Prop where
  disk : recv.unit.disk = name
  address : recv.unit.module = base.name
  contents : recv.unit.contents = text
  incorporates : Incorporates true recv.unit.parsed base recv.catalog
  issued : RecordsSchemes recv.unit.parsed name text recv.catalog

theorem core_file : Addition m file text (core m file text calls) :=
  ⟨rfl,rfl,rfl,core_names ..,.none⟩

inductive Parsed (file path text : String) : Option ParsedModule → Option Frame.Pending → Prop
  | ordinary (role : ¬Frame.isModule text) (read : parseModule file text .implementation = .ok src) :
      Parsed file path text (some src) (Frame.productFrame? path src)
  | mixed (role : Frame.isModule text) (read : readModuleParts file text (some path) .implementation = .ok ⟨values,frame⟩) :
      Parsed file path text (if values.declarations.isEmpty then none else some values) (some (Frame.visibleProducts frame values))

private theorem more {values : Option ParsedModule}
    (ok : values.elim (pure m) (fun u => Interface.collect m u file true text) = .ok out) :
    Incorporates true values m out := by
  cases values
  · cases ok; exact Extends.refl _
  · exact Collection.collected ok

private theorem frame_nominals (m : Interface) (f) : Extends m [] {m with nominals := nominals m f} :=
  Catalog.untouched rfl rfl (fun _ => rfl) id

theorem frame_file (source : Parsed file path text (if v.declarations.isEmpty then none else some v) (some f))
    (pass : mixed m file text v f = .ok recv) :
    Parsed file path text recv.unit.parsed recv.unit.framed ∧ Addition m file text recv := by
  unfold mixed at pass
  dsimp only at pass
  obtain ⟨before,add,pass⟩ := bind_ok pass
  split at pass <;> try contradiction
  simp only [pure_bind] at pass
  obtain ⟨env,_,pass⟩ := bind_ok pass
  cases pass
  have change_ := (core_names before file env.calls).append (frame_nominals _ f)
  exact ⟨source,rfl,rfl,rfl,(more add).last change_,(optional_schemes add).later change_⟩

theorem surface_file (ok : surface m file path text = .ok recv) :
    Parsed file path text recv.unit.parsed recv.unit.framed ∧ Addition m file text recv := by
  unfold surface at ok
  obtain ⟨⟨u,p⟩,read,ok⟩ := bind_ok ok
  have selected := ViveProofs.Parser.Modules.implementation_iff.mp read
  cases p with
  | some frame =>
    simp only [bind_pure] at ok
    exact frame_file (.mixed selected.1 selected.2) ok
  | none =>
    have source := Parsed.ordinary (path := path) selected.1 selected.2
    cases eq : Frame.productFrame? path u with
    | some frame =>
      have full : ¬u.declarations.isEmpty := by
        intro h
        simp [Frame.productFrame?,Frame.primitiveRecords,Array.isEmpty_iff.mp h] at eq
      simp only [eq,bind_pure,pure_bind] at ok source
      exact frame_file (by simpa only [full,↓reduceIte] using source) ok
    | none =>
      simp only [eq,pure_bind] at ok source
      obtain ⟨_,collect,ok⟩ := bind_ok ok
      cases ok
      exact ⟨source,rfl,rfl,rfl,Collection.collected collect,collected_schemes collect⟩

end ViveProofs.Effects.Package.Manifest
