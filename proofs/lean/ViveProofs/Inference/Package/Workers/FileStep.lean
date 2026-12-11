-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Local
import Vive.Core.Result

/-! Collection of one lowered group in a local file. The location
    and order are independent of diagnostics and the callable
    table. Annotation preserves the procedure, its source slots,
    its instruction body and its source coordinates. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (InputFile CompiledFiles SourcePaths annotate)
open Vive.Core.Result (bind_ok)
open Vive.Source (Declaration)

namespace Files

abbrev Row := String × Array Declaration
abbrev Group := Array Declaration
abbrev Tables := Pipeline.Declarations
abbrev Labels := Std.HashMap String String
abbrev Sealed := Std.HashSet String

theorem annotated (names : Labels) (sealed : Sealed) (d : Declaration) :
    let out := annotate names sealed d
    out.procedure = d.procedure ∧ out.body = d.body ∧ out.sourceSlots = d.sourceSlots ∧
      out.header.file = d.header.file ∧ out.header.number = d.header.number ∧ out.header.column = d.header.column ∧
      out.sourceName? = d.procedure.bind (fun p => names[p.name]?) := by
  unfold annotate
  dsimp only
  repeat' first | split | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def contents (wrappers : Tables) (row : Row) := row.2 ++ wrappers.getD row.1 #[]
def records (names : Labels) (sealed : Sealed) (wrappers : Tables) (row : Row) :=
  (contents wrappers row).map (annotate names sealed)

def sent (files : Array InputFile) (names : Labels) (sealed : Sealed) (wrappers : Tables) (row : Row) (disk : String) :=
  if localPath? files row.1 = some disk then (records names sealed wrappers row).toList else []

def Ready (files : Array InputFile) (wrappers : Tables) (row : Row) :=
  contents wrappers row ≠ #[] → ∃ disk, localPath? files row.1 = some disk

def bundle (path : String) (ds : Array Declaration) := Vive.Source.Module.mk (some path) ds []

def pack (path : String) (ds : List Declaration) := if ds.isEmpty then none else some (bundle path ds.toArray)

def Lookup (c : CompiledFiles) (groups : String → List Declaration) :=
  ∀ path, c.compiled[path]? = pack path (groups path)

def previous (c : CompiledFiles) (disk : String) := (c.compiled[disk]?.map (·.declarations)).getD #[]

theorem Lookup.previous (c : Lookup before groups) (disk : String) : Files.previous before disk = (groups disk).toArray := by
  unfold Files.previous
  rw [c disk]
  cases groups disk <;> simp [pack,bundle]

def deposit (before : CompiledFiles) (disk : String) (ds : Array Declaration) :=
  before.compiled.insert disk (bundle disk (previous before disk ++ ds))

private inductive Edit (files : Array InputFile) (names : Labels) (sealed : Sealed) (wrappers : Tables)
    (before out : CompiledFiles) (row : Row) : Prop where
  | skip (empty : contents wrappers row = #[]) (same : out.compiled = before.compiled)
  | place (disk : String) (selected : localPath? files row.1 = some disk) (exists_ : contents wrappers row ≠ #[])
      (stored : out.compiled = deposit before disk (records names sealed wrappers row))

private theorem edit (ok : CompiledFiles.place (SourcePaths.ofFiles files) wrappers names sealed before row = .ok out) :
    Edit files names sealed wrappers before out row := by
  unfold CompiledFiles.place at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    exact .skip (Array.isEmpty_iff.mp h) rfl
  · rename_i h
    simp only [pure_bind] at ok
    split at ok <;> try contradiction
    rename_i disk path
    obtain ⟨_,_,ok⟩ := bind_ok ok
    cases ok
    exact .place disk path (fun absent => h (Array.isEmpty_iff.mpr absent)) rfl

theorem step_ready (ok : CompiledFiles.place (SourcePaths.ofFiles files) wrappers names sealed before row = .ok out) : Ready files wrappers row := by
  intro nonempty
  cases edit ok with
  | skip empty => contradiction
  | place disk hit => exact ⟨disk,hit⟩

theorem update (ok : CompiledFiles.place (SourcePaths.ofFiles files) wrappers names sealed before row = .ok out) (h : Lookup before groups) :
    Lookup out (fun disk => groups disk ++ sent files names sealed wrappers row disk) := by
  intro disk
  cases edit ok with
  | skip empty same => simpa [sent,records,empty,same] using h disk
  | place path hit more stored =>
    have full : (records names sealed wrappers row).toList ≠ [] := by simp [records,more]
    rw [stored,deposit,Std.HashMap.getElem?_insert]
    by_cases eq : path = disk
    · subst disk
      simp [h.previous,sent,hit,pack,full]
      exact congrArg (bundle path) (Array.toList_inj.mp (by simp))
    · simpa [eq,sent,hit] using h disk

end Files

end ViveProofs.Inference.Package.Workers
