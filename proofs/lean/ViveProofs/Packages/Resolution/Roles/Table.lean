-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Roles.Bindings
import Vive.Core.KeyLower.Defaults
import ViveProofs.Packages.Resolution.Source

namespace ViveProofs.Packages.Resolution.Roles
open Vive.Core

open KeyLower Result

private theorem linked (blank : p.bindings = []) (ordinary : ∀ d ∈ scope.procs, d.isMethod = false)
    (run : Methods.link p scope = .ok methods) : methods = [] := by
  let initial : MethodTable := scope.procs.filterMap fun d =>
    if d.isMethod && (([] : MethodTable).lookup d.name).isNone then some (d.name,{hasDefault := false}) else none
  have h : initial = [] := List.filterMap_eq_nil_iff.mpr (fun d mem => by simp [ordinary d mem])
  unfold Methods.link at run
  rw [blank] at run
  simp only [List.forIn_nil,List.nil_append,pure_bind] at run
  unfold initial at h
  rw [h] at run
  exact (Except.ok.inj run).symm

private theorem direct (done : Admission.bindBodies p true {} none = .ok b) : b.methods = b.sourceMethods := by
  simp only [Admission.bindBodies,Admission.lowerSlices,↓reduceIte,pure_bind] at done
  repeat' obtain ⟨_,_,done⟩ := bind_ok done
  cases done
  rfl

theorem plain (headers : Headers img.program) (role_ : Declared img.program) (empty : img.program.bindings = [])
    (run : ConcreteImage.recheck img = .ok p) : p.methods = [] := by
  obtain ⟨_,prepared,rfl⟩ := img.recheck_prepared run
  obtain ⟨b,bound,facts,_,_,table_⟩ := Resolution.prepared prepared
  rw [table_,direct bound]
  exact linked (facts.bindings.trans empty) (methods_absent role_ headers bound) facts.authored

open ViveProofs.Typing.Producer.Templates (Library)

theorem recheck (source : CheckedForms p) (lib : wanted = [] ∨ Library)
    (made : ConcreteImage.build p entry all wanted layout = .ok img) (run : img.recheck = .ok graph) :
    graph.methods = [] :=
  plain (ViveProofs.Typing.Producer.Images.built_headers made lib) (built source lib made) (ConcreteImage.no_bindings made) run

theorem files (read_ : Vive.Compiler.fromFiles files_ = .ok p) (lib : wanted = [] ∨ Library)
    (made : ConcreteImage.build p entry all wanted layout = .ok img) (run : img.recheck = .ok graph) :
    graph.methods = [] :=
  recheck (fun _ h => fromFiles read_ h) lib made run

theorem generated {p : Checked} (source : CheckedForms p) (library : Library)
    (run : p.specializeRoots roots layout = .ok (g,named)) :
    (g.methods = p.methods ∧ named = []) ∨ g.methods = [] := by
  cases roots with
  | nil => cases run;exact .inl ⟨rfl,rfl⟩
  | cons root rest =>
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨all,_,run⟩ := bind_ok run
    obtain ⟨graph,origin,more⟩ := bind_ok run
    cases graph with
    | some _ =>
      cases more
      obtain ⟨which,_,_⟩ := sourceGraphWith_results origin
      left;refine ⟨?_,rfl⟩
      rw [which]
    | none =>
      rcases lowerInstances_build more with ⟨bad,_⟩|⟨want,img,checked_,made,again,cut⟩
      · contradiction
      exact .inr (cut.2.2.1.trans (recheck source (.inr library) made again))

theorem files_specialized (read_ : Vive.Compiler.fromFiles files_ = .ok p) (lib : Library)
    (run : p.specializeRoots roots layout = .ok (g,named)) :
    (g.methods = p.methods ∧ named = []) ∨ g.methods = [] := generated (fun _ m => fromFiles read_ m) lib run

end ViveProofs.Packages.Resolution.Roles
