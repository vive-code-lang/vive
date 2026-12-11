-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Files

/-! A lowerer's authored path resolves to itself when it is a
    local parsed file. Otherwise it resolves to the first parsed
    source file in manifest order. An external logical path is
    assigned a local home only if such a file exists. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Inputs InputFile SourcePaths)

def Local (files : Array InputFile) (path : String) := ∃ f ∈ files, f.disk = path

def Destination (files : Array InputFile) (authored disk : String) :=
  (Local files authored ∧ authored = disk) ∨ (¬Local files authored ∧ ∃ f, files[0]? = some f ∧ f.disk = disk)

abbrev localPath? (files : Array InputFile) := (SourcePaths.ofFiles files).path?

private theorem within (files : Array InputFile) (p : String) :
    (SourcePaths.ofFiles files).localFiles.contains p ↔ Local files p := by
  have fold (xs : List InputFile) (seen : Std.HashSet String) :
      (xs.foldl (fun names f => names.insert f.disk) seen).contains p ↔ seen.contains p ∨ ∃ f ∈ xs, f.disk = p := by
    induction xs generalizing seen with
    | nil => simp
    | cons f fs ih => simp [ih,Std.HashSet.contains_insert,or_assoc,or_left_comm]
  simp [Local,SourcePaths.ofFiles,←Array.foldl_toList,fold]

theorem destination_iff (files : Array InputFile) (authored disk : String) :
    localPath? files authored = some disk ↔ Destination files authored disk := by
  unfold localPath? SourcePaths.path? Destination
  rw [←within]
  by_cases hit : (SourcePaths.ofFiles files).localFiles.contains authored = true
  · simp [hit]
  simp [hit]
  simp [SourcePaths.ofFiles,Option.map_eq_some]

theorem Destination.here (h : Destination files authored disk) : Local files disk := by
  rcases h with ⟨found,rfl⟩|⟨_,f,mem,rfl⟩
  · exact found
  · exact ⟨f,Array.mem_of_getElem? mem,rfl⟩

def Owned (inputs : Inputs) (path : String) := ∃ f ∈ inputs.units, f.parsed.isSome ∧ f.disk = path

def First (inputs : Inputs) (path : String) :=
  ∃ f : InputFile, f.disk = path ∧ f.parsed.isSome ∧
    ∃ pre post, inputs.units.toList = pre ++ f::post ∧ ∀ x ∈ pre, x.parsed = none

theorem local_file (i : Inputs) (name) : Local i.localSources name ↔ Owned i name := by
  simp [Local,Owned,Inputs.localSources,and_assoc]

private theorem first (i : Inputs) (name) :
    (∃ f, i.localSources[0]? = some f ∧ f.disk = name) ↔ First i name := by
  have pick : i.localSources[0]? = i.units.toList.find? (·.parsed.isSome) := by
    rw [←Array.getElem?_toList,Inputs.localSources,Array.toList_filter,←List.head?_filter,List.head?_eq_getElem?]
  simp only [pick,List.find?_eq_some_iff_append]
  simp [First,and_comm,and_left_comm,and_assoc]

def Routed (i : Inputs) (authored disk : String) :=
  (Owned i authored ∧ authored = disk) ∨ (¬ Owned i authored ∧ First i disk)

theorem routed_iff (i : Inputs) (authored disk) :
    localPath? i.localSources authored = some disk ↔ Routed i authored disk := by
  rw [destination_iff,Destination,local_file,first];rfl

theorem Routed.owned (h : Routed i from_ disk) : Owned i disk :=
  (local_file ..).mp (((destination_iff ..).mp ((routed_iff ..).mpr h)).here)

end ViveProofs.Inference.Package.Workers
