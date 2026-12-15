-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Roles.Lexical
import ViveProofs.Typing.Producer.Images

namespace ViveProofs.Packages.Resolution.Roles
open Vive.Core

open Result KeyLower
open Diagnostics.KeySources (Derived generated worker captured recipeOrigin)

def CheckedForms (p : Checked) := ∀ q ∈ p.procs, Separate q.decl

def Declared (p : Program) := ∀ d ∈ p.procs, Separate d

/-- Both programmatic and lexical clones copy their provider and
    method roles from the selected procedure. -/
theorem clone (run : KeyLower.clone (.build p named keyName) nameAt inst symbol = .ok q) :
    ∃ s ∈ p.procs, p.procedure inst.name = .ok s ∧
      q.isMethod = s.decl.isMethod ∧ q.nativeLeaf = s.decl.nativeLeaf := by
  unfold KeyLower.clone at run
  obtain ⟨d,read,run⟩ := bind_ok run
  refine ⟨d,procedure_member read,read,?_⟩
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok run
    cases run;exact ⟨rfl,rfl⟩
  simp only [pure_bind] at run
  split at run
  · cases run;exact ⟨rfl,rfl⟩
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases run;exact ⟨rfl,rfl⟩

private theorem copied (src : CheckedForms p) (run : KeyLower.clone (.build p named keyName) nameAt inst symbol = .ok q) : Separate q := by
  obtain ⟨d,m,_,kind,leaf⟩ := clone run
  unfold Separate;rw [kind,leaf];exact src d m

private theorem block : Separate (Keys.fromBlocks name src args locals outs parts_) := fun _ => rfl

private theorem template (lib : ∀ d ∈ source.procs, Separate d)
    (made : Diagnostics.KeySources.Derived source rs name req q) : Separate q := by
  cases made with
  | owned | integer | record | pipeline => exact block
  | template _ _ h =>
    have flag := lib _ (List.mem_of_find?_eq_some h)
    exact flag

private theorem separate_keys (h : Keys.generate rs wanted name = .ok out) : ∀ d ∈ out, Separate d := by
  have run := generated h
  have inputs : ∀ d ∈ captured.procs, Separate d := by
    intro d m
    obtain ⟨_,parsed,original,hit,rfl⟩ := recipeOrigin m
    exact lexical (d:=original) parsed hit
  intro d mem
  obtain ⟨_,_,item⟩ := run.member mem
  exact template inputs item

theorem built (src : CheckedForms p)
    (made : KeyLower.ConcreteImage.build p name all wanted = .ok image) : Declared image.program := by
  obtain ⟨workers,each,rest⟩ := bind_ok made
  obtain ⟨keys,produced,rest⟩ := bind_ok rest
  cases rest
  intro d member
  rcases List.mem_append.mp member with worker|key
  · obtain ⟨_,selected,rfl⟩ := List.mem_map.mp worker
    obtain ⟨⟨_,_⟩,_,cloned⟩ := mapM_produced each selected
    have ready := copied src cloned
    split <;> exact ready
  exact separate_keys produced _ key

end ViveProofs.Packages.Resolution.Roles
