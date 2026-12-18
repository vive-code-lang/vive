-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Reader
import ViveProofs.Diagnostics.Captured.Names
import ViveProofs.CoreSyntax.Linked.Source

/-! From the captured snapshot to the physical parser input before alias substitution. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Files Module Declaration parseCore coreBodies)
open CoreSyntax.Linked (Physical)

def parseAt (files : Files) (path text : String) :=
  match files.frameImports[path]? with
  | none => if files.names[path]?.isSome then coreBodies text (some path) {} {} else parseCore text (some path)
  | some imports => parseCore text (some path) imports files.preparedFrames[path]?

def callsAt (files : Files) (path : String) :=
  let env := (files.frameImports.getD path {}).calls
  (files.preparedFrames[path]?).elim env fun p => env.withLocals p.scope.calls

def Relinked (files : Files) (path : String) (raw unit : Module) :=
  ∃ linked, files.names[path]?.elim (.ok raw) (·.link raw (callsAt files path)) = .ok linked ∧
    unit = {linked with
      dependencies := files.dependencies[path]?.getD []
      frameNames := (files.names[path]?.getD {}).frameNames files.frameImports[path]?}

theorem moduleAt_linked {files : Files} (read : files.moduleAt path text = .ok unit) :
    ∃ raw, parseAt files path text = .ok raw ∧ Relinked files path raw unit := by
  unfold Files.moduleAt at read
  obtain ⟨raw,parsed,run⟩ := Result.bind_ok read
  obtain ⟨linked,ok,done⟩ := Result.bind_ok run
  refine ⟨raw,parsed,linked,?_,(Except.ok.inj done).symm⟩
  simpa only [callsAt,Std.HashMap.getD_eq_getD_getElem?] using ok

theorem Relinked.rows (h : Relinked files path raw unit) : Linked raw unit := by
  obtain ⟨linked,ok,rfl⟩ := h
  have kept : Linked raw linked := by
    cases names : files.names[path]? <;> rw [names] at ok
    · cases Except.ok.inj ok; exact .refl _
    · exact link ok
  exact ⟨kept.file,kept.each⟩

theorem moduleAt {files : Files} (read : files.moduleAt path text = .ok unit) :
    ∃ raw, parseAt files path text = .ok raw ∧ Linked raw unit := by
  obtain ⟨raw,parsed,ok⟩ := moduleAt_linked read
  exact ⟨raw,parsed,ok.rows⟩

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
    {files : Files} (read : files.moduleAt path text = .ok r.unit) :
    ∃ c : Command files path text r.index row, Name c.declaration p.sourceName := by
  obtain ⟨raw,parse_,linked⟩ := moduleAt read
  obtain ⟨d,mem,before⟩ := linked.each _ r.authored
  obtain ⟨proc,present,_⟩ := r.worker.identity
  have form := before.form (by rw [present];rfl) r.form
  obtain ⟨ln,idx,orig⟩ := before.rows _ _ r.selected
  refine ⟨⟨raw,parse_,d,mem,form,ln,idx,?_,?_⟩,before.name form (.worker r.worker)⟩
  · rw [r.location]
    simp only [Vive.Frontend.locatedLine,linked.file,orig.number,orig.file]
  · rw [←orig.kept.explicit_ r.explicit_]
    exact r.explicit_

theorem fromModule (r : CoreSyntax.Linked.SourceFault modules p pc row)
    {files : Files} (read : files.moduleAt path text = .ok r.unit) :
    Nonempty (Command files path text r.index row) := by
  obtain ⟨cmd,_⟩ := source r read
  exact ⟨cmd⟩

end ViveProofs.Diagnostics.Captured
