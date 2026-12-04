-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Left
import ViveProofs.Expressions.Views

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open ViveProofs.Expressions

/-- The provider-bearing lexical program and selected graph
    share the same captured input and entry symbol. -/
structure Translation (meaning : α → Lexical.Borrowed.Program) (src : Result α) (built : Result Checked)
    (name target : String) (nominal := false) extends Views.Preparation src built target where
  workers : Workers (meaning front) graph name target nominal

def Translation.read {meaning : α → Lexical.Borrowed.Program}
    (recipe : (source_ : α) → Selection.Names → Result (Lexical.Verifier (meaning source_) × (String → String)))
    (src : Result α) (built : Result Checked) (name target : String) (nominal := false) :
    Result (Translation meaning src built name target nominal) := do
  let files ← Views.Preparation.read src built target
  let (verify,symbol) ← recipe files.front files.names
  let workers ← certify verify files.graph symbol name target nominal
  return ⟨files,workers⟩

theorem Translation.origin (c : Translation meaning src built name target nominal) : src.map meaning = .ok (meaning c.front) :=
  congrArg (Except.map meaning) c.resolved

end ViveProofs.Scheduling.Admission.Dynamic.External
