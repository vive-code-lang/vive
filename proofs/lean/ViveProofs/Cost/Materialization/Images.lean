-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Materialization.Clones
import ViveProofs.Cost.Materialization.Templates
import ViveProofs.Cost.KeyRequests.Lexical

/-! Lexical checking, instance discovery, key planning and declaration reconstruction produce a concrete image for either scheduling layout. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Cost.Specialization (ordinary Discovered)
open KeyRequests (Receipt)

private theorem assigned (all : List ProcInstance) (f : Nat → ProcInstance → String) :
    (all.mapIdx fun i x => (x,f i x)).map Prod.fst = all := by
  apply List.ext_getElem <;> simp

/-- All cloning failures have been excluded by source admission and
    closed instance selection. The remaining diagnostic is exactly
    the result of generating the requested structural workers. -/
theorem build_error (ok : check src = .ok p) (found : p.instancesFrom roots = .ok all) :
    ConcreteImage.build p entry all ks mode = .error msg ↔
      Keys.generate p.records ks (keySymbol entry ks) (helperSymbol entry) = .error msg := by
  let symbol := fun (i : Nat) => freshPrefix entry ++ "proc_" ++ toString i
  let name := fun i x => if x == ProcInstance.mk entry [] then entry else symbol i
  let ns := all.mapIdx fun j i => (i,name j i)
  obtain ⟨ps,copied⟩ := copies ok found (named:=ns) (assigned all name)
    (name:=symbol) (key:=keySymbol entry ks) (clock:=mode.clock p ns)
  simp only [ns,name,symbol] at copied
  simp only [ConcreteImage.build,copied,bind,Except.bind]
  cases Keys.generate p.records ks (keySymbol entry ks) (helperSymbol entry) <;> simp [pure,Except.pure]

theorem build (ok : check src = .ok p) (found : p.instancesFrom roots = .ok all)
    (plan : requests p all = .ok keys) (lib : keys = [] ∨ Library.Available) :
    ∃ image, ConcreteImage.build p entry all keys mode = .ok image := by
  cases e : ConcreteImage.build p entry all keys mode
  · have err := (build_error ok found).mp e
    rcases lib with rfl|present
    · cases err
    obtain ⟨_,success⟩ := Library.supplied present (KeyRequests.receipt plan).known (name:=keySymbol entry keys) (helpers:=helperSymbol entry)
    rw [success] at err
    cases err
  exact ⟨_,rfl⟩

structure Created (p : Checked) (roots : List ProcInstance) (entry : String) (mode : ImageLayout)
    (all : List ProcInstance) (ks : List Requests.Key) (image : ConcreteImage) : Prop where
  selected : Discovered p roots all
  requests : KeyLower.requests p all = .ok ks
  schedule : Receipt p all ks
  built : ConcreteImage.build p entry all ks mode = .ok image

theorem files (src : Vive.Compiler.fromFiles fs = .ok p) (inputs : roots ⊆ ordinary p)
    (supplied : Library.Available) (entry : String) (mode : ImageLayout) :
    ∃ all ks image, Created p roots entry mode all ks image := by
  obtain ⟨all,ks,seen,issued,proof⟩ := KeyRequests.files src inputs
  obtain ⟨_,_,_,_,_,_,ok⟩ := (Surface.admit_iff ..).mp src
  obtain ⟨img,built⟩ := build ok seen.1 issued (.inr supplied)
  exact ⟨_,_,_,seen,issued,proof,built⟩

theorem entry (src : Vive.Compiler.fromFiles fs = .ok p) (known : p.findProc? name = some q) (closed : q.decl.params = [])
    (library_ : Library.Available) (mode : ImageLayout) :
    ∃ all keys image, concreteInstances p name = .ok all ∧ Created p [⟨name,[]⟩] name mode all keys image := by
  have root : Packages.Resolution.ClosedInput p ⟨name,[]⟩ := ⟨rfl,_,known,by simp [closed]⟩
  obtain ⟨all,ks,img,built⟩ := files (roots:=[⟨name,[]⟩]) src (fun _ m=>List.mem_singleton.mp m ▸ root.member) library_ name mode
  refine ⟨all,ks,img,?_,built⟩
  simpa [concreteInstances,Packages.Instances.procedure_iff.mpr known,closed,Checked.reachableInstances,bind,Except.bind] using built.selected.1

end ViveProofs.Cost.Materialization
