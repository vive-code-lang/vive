-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Generation
import Vive.Core.KeyProcedures

/-! Connect selected workers to their requests and the parsed owner recipes. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

def files : Vive.Source.Files := (Keys.keyFiles Keys.structuralKeySource).toOption.getD {}

def bundled := Keys.keyFiles Keys.structuralKeySource >>= Vive.Frontend.fromFiles

def captured : Program := (bundled.map (fun d => Keys.recipes d.program)).toOption.getD {}

/-- Every emitted template comes from the original parsed source.
    Direct traversals do not need a library declaration. -/
theorem recipeOrigin (hit : d ∈ captured.procs) :
    ∃ lib, Vive.Frontend.fromFiles files = .ok lib ∧ ∃ src ∈ lib.program.procs, Keys.recipe src = d := by
  unfold captured bundled at hit
  cases bound : Keys.keyFiles Keys.structuralKeySource with
  | error _ => simp [bound,bind,Except.bind,Except.map,Except.toOption] at hit
  | ok fs =>
    have same : files = fs := by unfold files; rw [bound]; rfl
    rw [same]
    cases read : Vive.Frontend.fromFiles fs <;> simp [bound,bind,Except.bind,read,Except.map,Except.toOption] at hit
    exact ⟨_,rfl,List.mem_map.mp hit⟩

theorem generated (run : Keys.generate records requests name = .ok out) :
    Ordered captured records name requests out :=
  fromLibrary run

theorem Ordered.member (built : Ordered lib records name requests out) (mem : q ∈ out) :
    ∃ request ∈ requests, Derived lib records name request q := by
  obtain ⟨pc,found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨req,source,recipe⟩ := built.item found
  exact ⟨req,List.mem_of_getElem? source,recipe⟩

end ViveProofs.Diagnostics.KeySources
