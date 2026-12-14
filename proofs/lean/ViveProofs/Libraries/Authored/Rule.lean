-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract
import ViveProofs.Libraries.Authored.Guarantee

/-! A functional rule describes the complete input and the expected
    return of a checked procedure. Its proof supplies either a
    counted exact result or a finite return with a postcondition. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

open Reference.Library.Adapter

abbrev Meaning := Raw.Meaning

structure Rule where
  meaning : Meaning
  Input : Type
  guarantee : Guarantee
  spec : Input → guarantee.Statement
  read? : (p : Checked) → (proc : CheckedProc) → Option (guarantee.Proof spec p proc)
def Rule.ofCounted (c : Raw.Contract) : Rule :=
  ⟨c.meaning,c.Input,.counted,c.spec,c.read?⟩

def rule {I : Type} (name input success refusal frame unit : String) (spec : I → Call)
    (read? : (p : Checked) → (proc : CheckedProc) → Option (Implementation spec p proc)) : Rule :=
  .ofCounted (Raw.rule name input success refusal frame unit spec read?)
def relation {I : Type} (name input success refusal frame : String) (spec : I → Requirement)
    (read? : (p : Checked) → (proc : CheckedProc) → Option (Guarantee.postcondition.Proof spec p proc)) : Rule :=
  ⟨⟨name,input,success,refusal,frame,"finite execution"⟩,I,.postcondition,spec,read?⟩

abbrev Registry := (name : String) → (types : List Ty) → Option Rule

def Rule.countedRegistry (get : Raw.Registry) : Registry := fun name args =>
  (get name args).map Rule.ofCounted

end ViveProofs.Libraries.Authored
