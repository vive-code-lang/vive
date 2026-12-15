-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Materialization.Clones
import Vive.Core.Keys.Generation
import ViveProofs.Cost.KeyRequests.Lexical

/-! Lexical checking, instance discovery, key planning and declaration reconstruction produce a concrete image. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Cost.Specialization (ordinary Discovered)
open KeyRequests (Receipt)

open Keys
open KeyRequests (Concrete Recipe)

private theorem prepare (body_ : Recipe rs (k,t) children) : ∃ d, Keys.derive rs k t name = .ok d := by
  cases body_ with
  | borrowed h => simp [pure,Except.pure,Keys.derive,h]
  | fold => simp [pure,Except.pure,Keys.derive,Kind.borrowed?,bind,Except.bind]
  | record op row => simp [pure,Except.pure,Keys.derive,op.1,op.2,row,integerLeaf,bind,Except.bind]
  | scalar op val =>
    cases val <;> simp [pure,Except.pure,Keys.derive,op.1,op.2,integerLeaf,bind,Except.bind]

theorem generates (values : ∀ key ∈ req, Concrete rs key.2) :
    ∃ out, generate rs req name = .ok out := by
  unfold generate
  induction req with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp values
    obtain ⟨_,recipe⟩ := valid.recipe
    obtain ⟨d,one⟩ := prepare (name:=name) recipe
    obtain ⟨ds,later⟩ := ih rest
    rw [List.mapM_cons]
    exact ⟨d::ds,by simp [pure,Except.pure,one,later,bind,Except.bind]⟩

/-- All cloning failures have been excluded by source admission and
    closed instance selection. The remaining diagnostic is exactly
    the result of generating the requested structural workers. -/
theorem build_error (ok : check src = .ok p) (found : p.instancesFrom roots = .ok all) :
    ConcreteImage.build p entry all ks = .error msg ↔
      Keys.generate p.records ks (keySymbol entry) = .error msg := by
  obtain ⟨ps,copied⟩ := copies ok found (named:=workerNames entry all) workerNames_instances
    (name:=instanceSymbol entry) (key:=keySymbol entry)
  simp only [ConcreteImage.build,copied,bind,Except.bind]
  cases Keys.generate p.records ks (keySymbol entry) <;> simp [pure,Except.pure]

theorem build (ok : check src = .ok p) (found : p.instancesFrom roots = .ok all)
    (plan : requests p all = .ok keys) :
    ∃ image, ConcreteImage.build p entry all keys = .ok image := by
  cases e : ConcreteImage.build p entry all keys
  · have err := (build_error ok found).mp e
    obtain ⟨_,success⟩ := generates (KeyRequests.receipt plan).known (name:=keySymbol entry)
    rw [success] at err
    cases err
  exact ⟨_,rfl⟩

structure Created (p : Checked) (roots : List ProcInstance) (entry : String)
    (all : List ProcInstance) (ks : List Requests.Key) (image : ConcreteImage) : Prop where
  selected : Discovered p roots all
  requests : KeyLower.requests p all = .ok ks
  schedule : Receipt p all ks
  built : ConcreteImage.build p entry all ks = .ok image

theorem files (src : Vive.Compiler.fromFiles fs = .ok p) (inputs : roots ⊆ ordinary p) (entry : String) :
    ∃ all ks image, Created p roots entry all ks image := by
  obtain ⟨all,ks,seen,issued,proof⟩ := KeyRequests.files src inputs
  obtain ⟨_,_,_,_,_,_,ok⟩ := (Surface.admit_iff ..).mp src
  obtain ⟨img,built⟩ := build ok seen.1 issued
  exact ⟨_,_,_,seen,issued,proof,built⟩

theorem entry (src : Vive.Compiler.fromFiles fs = .ok p) (known : p.findProc? name = some q) (closed : q.decl.params = []) :
    ∃ all keys image, concreteInstances p name = .ok all ∧ Created p [⟨name,[]⟩] name all keys image := by
  have root : Packages.Resolution.ClosedInput p ⟨name,[]⟩ := ⟨rfl,_,known,by simp [closed]⟩
  obtain ⟨all,ks,img,built⟩ := files (roots:=[⟨name,[]⟩]) src (fun _ m=>List.mem_singleton.mp m ▸ root.member) name
  exact ⟨all,ks,img,(KeyRequests.concrete_entry known closed).trans built.selected.1,built⟩

end ViveProofs.Cost.Materialization
