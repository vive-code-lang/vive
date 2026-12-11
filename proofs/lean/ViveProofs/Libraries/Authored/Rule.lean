-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Guarantee

/-! A functional rule describes the complete input and the expected
    return of a checked procedure. Its proof supplies either a
    counted exact result or a finite return with a postcondition. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

open Reference.Library.Adapter

structure Meaning where
  model : String
  input : String
  success : String
  refusal : String
  frame : String
  unit : String
structure Rule where
  meaning : Meaning
  Input : Type
  guarantee : Guarantee
  spec : Input → guarantee.Statement
  read? : (p : Checked) → (proc : CheckedProc) → Option (guarantee.Proof spec p proc)
def rule {I : Type} (name input success refusal frame unit : String) (spec : I → Call)
    (read? : (p : Checked) → (proc : CheckedProc) → Option (Implementation spec p proc)) : Rule :=
  ⟨⟨name,input,success,refusal,frame,unit⟩,I,.counted,spec,read?⟩
def relation {I : Type} (name input success refusal frame : String) (spec : I → Requirement)
    (read? : (p : Checked) → (proc : CheckedProc) → Option (Guarantee.postcondition.Proof spec p proc)) : Rule :=
  ⟨⟨name,input,success,refusal,frame,"finite execution"⟩,I,.postcondition,spec,read?⟩

abbrev Registry := (name : String) → (types : List Ty) → Option Rule

end ViveProofs.Libraries.Authored
