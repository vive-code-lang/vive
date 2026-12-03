-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Hosted
import Vive.Compiler.Correspondence.Lexical.Services.Library

/-! Interpret the client's resolved declarations and its library's
    separately parsed labelled procedures. The independent evaluator
    follows an arbitrary number of backedges and nested service calls.
    The compiled execution includes the physical provider adapters. -/
namespace ViveProofs.Expressions.Components
open Vive.Core Vive.Compiler.Correspondence
open Clients (sources compiled)

def meaning (s : Clients.Sources) := Lexical.Borrowed.Program.components s.client s.library s.direct

/-- The lexical program depends only on the saved documents and their
    import bindings, through both client and provider reconstruction. -/
def ofText (input : Clients.Text) := input.read.map meaning

def program (s : Supplied.Snapshot) := ofText (.capture s)

abbrev Certificate (s : Supplied.Snapshot) (name : String) (target := name) (enabled := false) :=
  Views.Translation meaning (sources s) (compiled s) name target enabled

def certify (s : Supplied.Snapshot) (name : String) (target := name) (enabled := false) : Result (Certificate s name target enabled) :=
  Views.Translation.check _ (sources s) (compiled s) name target fun src graph names =>
    Lexical.Borrowed.certifyComponents src.client src.library graph names name target src.direct enabled

theorem source_iff (cert : Certificate snapshot name target) :
    Views.Evaluated (ofText (.capture snapshot)) name args policy m v z ↔
    Views.CompiledEmits (compiled snapshot) target args policy m v z := cert.evaluate_iff

def receives (src : Clients.Text) (name : String) (args : Lexical.Borrowed.Actuals) (policy : RunPolicy)
    (oracle : Reference.Provider.Oracle σ) (before : Reference.Memory × σ) (v : Option Lexical.Packet)
    (after_ : Reference.Memory × σ) :=
  ∃ p, ofText src = .ok p ∧ ((p.serial policy).on (.host true oracle)).produces name args before v after_

theorem hosted_iff (c : Certificate s name target true) (valid : Lexical.HostFrame.conforms c.graph oracle) :
    receives (.capture s) name args policy oracle a v z ↔ Clients.runs s target args policy oracle a v z := by
  have read : ofText (.capture s) = .ok (meaning c.front) := c.original
  have found := c.lexical.selected
  simp at found
  simp [receives,Clients.runs,read,c.built,c.selected,found]
  exact c.lexical.hosted_iff valid

def standalone (d : Documents) := (Clients.standalone d).map meaning

abbrev Files (files : Vive.Source.Files) (name : String) (target := name) :=
  Views.Translation meaning (Clients.standalone (.capture files)) (Vive.Compiler.fromFiles files) name target

def certifyFiles (files : Vive.Source.Files) (name : String) (target := name) : Result (Files files name target) :=
  Views.Translation.check _ (Clients.standalone (.capture files)) (Vive.Compiler.fromFiles files) name target fun src graph names =>
    Lexical.Borrowed.certifyComponents src.client src.library graph names name target src.direct

theorem files_iff (cert : Files src name target) :
    Views.Evaluated (standalone (.capture src)) name args policy m v z ↔
    Views.CompiledEmits (Vive.Compiler.fromFiles src) target args policy m v z := cert.evaluate_iff

/-- Validated workers whose textual inputs agree have identical
    observations, including the resulting memory. -/
theorem shared_text (a : Certificate left name target) (b : Certificate right name other)
    (same : Clients.Text.capture left = Clients.Text.capture right) :
    Views.CompiledEmits (compiled left) target args policy m v z ↔
    Views.CompiledEmits (compiled right) other args policy m v z := by
  rw [←source_iff a,←source_iff b,same]

theorem shared_files (a : Files left name target) (b : Files right name other)
    (same : Documents.capture left = Documents.capture right) :
    Views.CompiledEmits (Vive.Compiler.fromFiles left) target args policy m v z ↔
    Views.CompiledEmits (Vive.Compiler.fromFiles right) other args policy m v z := by
  rw [←files_iff a,←files_iff b,same]

end ViveProofs.Expressions.Components
