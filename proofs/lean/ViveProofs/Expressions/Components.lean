-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Clients
import Vive.Compiler.Correspondence.Lexical.Services.Library

/-! Interpret the client's resolved declarations and its library's
    separately parsed labelled procedures. The independent evaluator
    follows an arbitrary number of backedges and nested service calls.
    The compiled execution includes the physical provider adapters. -/
namespace ViveProofs.Expressions.Components
open Vive.Core Vive.Compiler.Correspondence
open Clients (sources compiled)

def meaning (s : Clients.Sources) := Lexical.Borrowed.Program.components s.client s.library
def program (s : Supplied.Snapshot) := (sources s).map meaning

abbrev Certificate (s : Supplied.Snapshot) (name : String) (target := name) :=
  Views.Translation meaning (sources s) (compiled s) name target

def certify (s : Supplied.Snapshot) (name : String) (target := name) : Result (Certificate s name target) :=
  Views.Translation.check _ (sources s) (compiled s) name target fun src graph names =>
    Lexical.Borrowed.certifyComponents src.client src.library graph names name target

theorem source_iff (cert : Certificate snapshot name target) :
    Views.Evaluated (program snapshot) name args policy memory value final ↔
    Views.CompiledEmits (compiled snapshot) target args policy memory value final := cert.evaluate_iff

end ViveProofs.Expressions.Components
