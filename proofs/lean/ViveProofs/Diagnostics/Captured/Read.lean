-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Reader
import ViveProofs.Diagnostics.Captured.Names
import ViveProofs.CoreSyntax.Linked.Source

/-! From the captured snapshot to the physical parser input before alias substitution. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Files Module Declaration parse parseCore FileNames)
open CoreSyntax.Linked (Physical)

/-- The physical parser branch of the snapshot reader, selected
    in the absence of a retained frame or linked brace module. -/
structure Reads (files : Files) (path : String) : Prop where
  frame : files.frames[path]? = none
  braces : files.surfaceModules[path]? = none

def parseAt (files : Files) (path text : String) :=
  match files.frameImports[path]? with
  | none => parse text (some path)
  | some imports => parseCore text (some path) imports files.preparedFrames[path]?

private theorem attach (names : Option FileNames) (raw : Module) (deps : List String) :
    Linked raw {(names.elim raw (·.link raw)) with dependencies := deps} := by
  cases names with
  | none => exact ⟨rfl,(Linked.refl raw).each⟩
  | some names => exact ⟨(link names raw).file,(link names raw).each⟩

def relink (files : Files) (path : String) (raw : Module) : Module :=
  {(files.names[path]?).elim raw (·.link raw) with dependencies := files.dependencies[path]?.getD []}

theorem moduleAt_linked (reader : Reads files path) (read : files.moduleAt path text = .ok unit) :
    ∃ raw, parseAt files path text = .ok raw ∧ unit = relink files path raw := by
  cases imp : files.frameImports[path]? <;>
    simp only [Files.moduleAt,reader.frame,reader.braces,Option.isNone_none,if_true,imp,pure_bind] at read
  all_goals
    obtain ⟨raw,input,remaining⟩ := Result.bind_ok read
    refine ⟨raw,by simpa [parseAt,imp] using input,?_⟩
    try obtain ⟨_,_,remaining⟩ := Result.bind_ok remaining
    cases Except.ok.inj remaining
    rfl

theorem moduleAt (reader : Reads files path) (read : files.moduleAt path text = .ok unit) :
    ∃ raw, parseAt files path text = .ok raw ∧ Linked raw unit := by
  obtain ⟨raw,source,rfl⟩ := moduleAt_linked reader read
  exact ⟨raw,source,attach _ _ _⟩

/-- The issuing declaration and instruction prior to lexical name
    substitution, with the original ordinal inside the declaration. -/
structure Command (files : Files) (path text : String) (i : Nat) (line : Line) where
  unit : Module
  parsed : parseAt files path text = .ok unit
  declaration : Declaration
  member : declaration ∈ unit.declarations.toList
  form : Physical declaration.header.words
  row : Vive.Source.Line
  at_ : declaration.body[i]? = some row
  location : line.location = (Vive.Frontend.locatedLine (unit.file.getD "") row).location
  explicit_ : command row.words = ["fault"]

theorem source (r : CoreSyntax.Linked.SourceFault modules p pc row)
    (mode : Reads files path) (read : files.moduleAt path text = .ok r.unit) :
    ∃ c : Command files path text r.index row, Name c.declaration p.sourceName := by
  obtain ⟨raw,parse_,linked⟩ := moduleAt mode read
  obtain ⟨d,mem,before⟩ := linked.each _ r.authored
  obtain ⟨proc,present,_⟩ := r.worker.identity
  have form := before.form (by rw [present];rfl) r.form
  obtain ⟨ln,idx,orig⟩ := before.rows _ _ r.selected
  refine ⟨⟨raw,parse_,d,mem,form,ln,idx,?_,?_⟩,before.name (.worker r.worker)⟩
  · rw [r.location]
    simp only [Vive.Frontend.locatedLine,linked.file,orig.number,orig.file]
  · rw [←orig.kept.explicit_ r.explicit_]
    exact r.explicit_

theorem fromModule (r : CoreSyntax.Linked.SourceFault modules p pc row)
    (mode : Reads files path) (read : files.moduleAt path text = .ok r.unit) :
    Nonempty (Command files path text r.index row) := by
  obtain ⟨cmd,_⟩ := source r mode read
  exact ⟨cmd⟩

end ViveProofs.Diagnostics.Captured
