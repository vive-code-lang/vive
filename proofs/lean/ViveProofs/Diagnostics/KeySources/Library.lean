-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Generation
import Vive.Core.KeyProcedures

/-! Library recipes and their appended helpers preserve parameters, lexical headers and body indices. -/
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

theorem generated (run : Keys.generate records requests name helpers = .ok out) :
    Built captured records requests name helpers out :=
  fromLibrary run

theorem Built.member (built : Built lib records requests name helpers out) (mem : q ∈ out) :
    (∃ request ∈ requests, Derived lib records name helpers request q) ∨
      ∃ d ∈ lib.procs, q = helper helpers d := by
  obtain ⟨made,notes,order,rfl⟩ := built
  rcases List.mem_append.mp mem with hit|hit
  · obtain ⟨pc,found⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨req,source,recipe⟩ := order.item found
    exact .inl ⟨req,List.mem_of_getElem? source,recipe⟩
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨d.val,d.property,rfl⟩

structure Renamed (source out : Proc) (names : String → String) : Prop where
  params : out.params = source.params
  origin : out.origin = source.origin
  lexical : out.sourceName = source.sourceName
  location : out.location = source.location
  labels : out.labels = source.labels
  body : out.body = source.body.map (Keys.renameCall names)

theorem renamedWorker (d k t name helpers) : Renamed d (worker name helpers k t d) (target name helpers k t) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem renamedHelper (d helpers) : Renamed d (helper helpers d) helpers :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Renamed.site {i : Nat} (h : Renamed d w names) (hit : w.body[i]? = some line) :
    ∃ original, d.body[i]? = some original ∧ Keys.renameCall names original = line := by
  rw [h.body,Array.getElem?_map] at hit
  exact Option.map_eq_some'.mp hit

theorem Renamed.fault {i : Nat} (h : Renamed d w names) (hit : w.body[i]? = some line)
    (fault : line.words = ["fault"]) : d.body[i]? = some line := by
  obtain ⟨source,found,rfl⟩ := h.site hit
  unfold Keys.renameCall at fault ⊢
  split at fault
  · simp [Line.words,Vive.Source.Instruction.words] at fault
  · exact found

end ViveProofs.Diagnostics.KeySources
