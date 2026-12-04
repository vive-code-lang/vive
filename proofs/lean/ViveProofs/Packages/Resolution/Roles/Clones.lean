-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Roles.Lexical
import ViveProofs.Typing.Producer.Images

namespace ViveProofs.Packages.Resolution.Roles
open Vive.Core

open Result KeyLower
open Diagnostics.KeySources (Derived generated worker)

def CheckedForms (p : Checked) := ∀ q ∈ p.procs, Concrete q.decl

def Declared (p : Program) := ∀ d ∈ p.procs, Concrete d

/-- Both programmatic and lexical clones copy their provider and
    method roles from the selected procedure. -/
theorem clone (run : KeyLower.clone p named nameAt inst symbol keyName clock = .ok q) :
    ∃ s ∈ p.procs, p.procedure inst.name = .ok s ∧
      q.isMethod = s.decl.isMethod ∧ q.nativeLeaf = s.decl.nativeLeaf ∧ q.floatFamily = s.decl.floatFamily := by
  unfold KeyLower.clone at run
  obtain ⟨d,read,run⟩ := bind_ok run
  refine ⟨d,procedure_member read,read,?_⟩
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run;exact ⟨rfl,rfl,rfl⟩
  simp only [pure_bind] at run
  split at run
  · cases run;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases run;exact ⟨rfl,rfl,rfl⟩

private theorem copied (src : CheckedForms p) (run : KeyLower.clone p named nameAt inst symbol keyName clock = .ok q) : Concrete q := by
  obtain ⟨d,m,_,kind,leaf,fam⟩ := clone run
  unfold Concrete Separate;rw [kind,leaf,fam];exact src d m

private theorem block : Separate (Keys.fromBlocks name src args locals outs parts_) := fun _ => rfl

private theorem template (lib : ∀ d ∈ source.procs, Separate d)
    (made : Diagnostics.KeySources.Derived source rs name rename req q) : Separate q := by
  cases made with
  | owned kind part t _ =>
    unfold Keys.owned
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | exact block | split
  | integer kind domain =>
    unfold Keys.integerTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | exact block | split
  | record kind sym ts found =>
    unfold Keys.recordTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | exact block | split
  | template _ _ h =>
    have flag := lib _ (List.mem_of_find?_eq_some h)
    unfold worker
    split <;> exact flag

private theorem separate_helpers (h : Keys.generate rs wanted name helpers = .ok out) : ∀ d ∈ out, Separate d := by
  rcases generated h with ⟨_,rfl⟩|⟨lib,parsed,run⟩
  · simp
  have inputs : ∀ d ∈ (Keys.recipes lib.program).procs, Separate d := by
    intro d m
    obtain ⟨original,hit,rfl⟩ := List.mem_map.mp m
    have was := lexical parsed hit
    exact was
  intro d mem
  rcases run.member mem with ⟨_,_,item⟩|⟨d,src,rfl⟩
  · exact template inputs item
  · have ok := inputs d src
    exact ok

theorem built (src : CheckedForms p) (lib : wanted = [] ∨ ViveProofs.Typing.Producer.Templates.Library)
    (made : KeyLower.ConcreteImage.build p name all wanted layout = .ok image) : Declared image.program := by
  obtain ⟨workers,each,rest⟩ := bind_ok made
  obtain ⟨helpers,produced,rest⟩ := bind_ok rest
  cases rest
  intro d member
  rcases List.mem_append.mp member with worker|helper
  · obtain ⟨_,selected,rfl⟩ := List.mem_map.mp worker
    obtain ⟨⟨_,_⟩,_,cloned⟩ := mapM_produced each selected
    have ready := copied src cloned
    split <;> exact ready
  exact ⟨separate_helpers produced _ helper,(ViveProofs.Typing.Producer.Templates.headers produced lib _ helper).2.1⟩

end ViveProofs.Packages.Resolution.Roles
