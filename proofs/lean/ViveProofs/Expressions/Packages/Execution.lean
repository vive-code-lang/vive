-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Packages.Declarations
import ViveProofs.Expressions.Views

/-! Interpret the local manifest and documents with the explicitly imported
    archives. Source execution recovers the logical packet through the
    declared result convention, including a split return tag. -/
namespace ViveProofs.Expressions.Packages
open Vive.Core Vive.Compiler.Correspondence

open Vive.Compiler Reference
open Lexical (Packet)
open Lexical.Borrowed (Actuals)

def Text.program (t : Text) := t.read.map Meaning.program

def Text.format (t : Text) (name : String) := t.read.toOption.elim Lexical.Encoding.packet (·.format name)

def Text.accepts (t : Text) (name : String) (args : Actuals) :=
  ∃ p d, t.program = .ok p ∧ p name = some d ∧ d.decl.accepts args

abbrev Resolved (read : Result Meaning) (compiled : Result Checked) (name target : String) :=
  Views.Translation Meaning.program read compiled name target false true (·.format name)

def Resolved.check (read : Result Meaning) (compiled : Result Checked) (name target : String) :
    Result (Resolved read compiled name target) :=
  Views.Translation.project Meaning.program (·.format name) read compiled name target
    (fun src input g names => src.verify input g names name target)

abbrev Manifest (text : Text) (units : List Package.Unit) (name : String) (target := name) :=
  Resolved text.read (Package.link units) name target

def certifyText (t : Text) (units : List Package.Unit) (name : String) (target := name) : Result (Manifest t units name target) :=
  Resolved.check t.read (Package.link units) name target

def Text.emits (t : Text) (compiled : Result Checked) (name target : String) (args : Actuals)
    (policy : RunPolicy) (mem : Memory) (v : Option Packet) (final : Memory) :=
  Views.CompiledEmits compiled target args policy mem v final (t.format name)

theorem Resolved.emits_iff (c : Resolved t.read compiled name target) (valid : Text.accepts t name args) :
    Views.Evaluated t.program name args policy m value final ↔
      t.emits compiled name target args policy m value final := by
  have source : t.program = .ok c.front.program := c.original
  have shape : t.format name = c.front.format name := by simp [Text.format,c.resolved,Except.toOption]
  have found := c.lexical.selected
  simp at found
  have body : c.front.program name = some c.lexical.entry.defn := c.lexical.entry.body
  have domain : c.lexical.entry.defn.decl.accepts args := by simpa [Text.accepts,source,body] using valid
  simpa [Views.Evaluated,Text.emits,Views.CompiledEmits,source,shape,c.built,c.selected,found,Lexical.Borrowed.Program.evaluate_iff] using
    c.lexical.projected_iff (policy := policy) (m := m) (val := value) (s := final) domain

theorem text_iff (c : Manifest text units name target) (valid : text.accepts name args) :
    Views.Evaluated text.program name args policy m value final ↔ text.emits (Package.link units) name target args policy m value final :=
  Resolved.emits_iff c valid

theorem shared_manifest (a : Manifest text units name target) (b : Manifest text packages name other) (valid : text.accepts name args) :
    text.emits (Package.link units) name target args policy m value final ↔
      text.emits (Package.link packages) name other args policy m value final :=
  (text_iff a valid).symm.trans (text_iff b valid)

end ViveProofs.Expressions.Packages
