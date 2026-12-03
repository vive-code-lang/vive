-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Layout.Retained
import Vive.Compiler.Correspondence.Lexical.Services.Verifier

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open ViveProofs.Scheduling.Admission (Declarations Origin)

namespace Client

/-- A source catalog with supplied raw operations. Each
    operation is interpreted according to its source script or
    declared procedure, in the calling routine's lexical scope. -/
structure Supplied where
  catalog : Declarations
  contracts : Contracts

instance : Origin Supplied where
  program c := (Borrowed.Program.catalog c.catalog).supply c.contracts
  parent c name := Origin.parent c.catalog name
  check src graph names key target denials nominal layout _ :=
    let p := Borrowed.Program.catalog src.catalog
    let reader := Borrowed.Verifier.supply p (Borrowed.catalogVerifier src.catalog) src.contracts
    Borrowed.verify reader graph (physical names) key target denials false nominal layout

instance : Layout.Interface Supplied := ⟨Supplied.catalog⟩

def linked (src : Declarations) (input : Checked) : Supplied := ⟨src,Services.declared src input⟩

def interpret (src : Declarations) (input : Checked) (name : String) (xs : List HostInput) (n : Nat) (policy : RunPolicy := {}) :=
  Layout.interpret (linked src input) name xs n policy

abbrev Verified (src : Declarations) (input : Checked) (name : String) (nominal := false) :=
  Layout.Verified (linked src input) input name nominal

def certify (src : Declarations) (input : Checked) (name : String) (nominal := false) :
    Result (Verified src input name nominal) := Layout.certify (linked src input) input name nominal

/-- Evaluate retained value bodies with the raw service scripts
    reconstructed from the input declarations. The host executes
    the selected, specialized workers. -/
theorem public_iff (c : Verified src input name) :
    (∃ n, runHostObserved input name xs n policy = .ok result) ↔
      (∃ n, interpret src input name xs n policy = some result) := Layout.public_iff c

theorem nominal_iff (c : Verified src input name true) (valid : accepted (.ok (Borrowed.Program.client src input)) name xs) :
    (∃ n, runHostObserved input name xs n policy = .ok result) ↔
      (∃ n, interpret src input name xs n policy = some result) := Layout.nominal_iff c valid

end Client

end ViveProofs.Scheduling.Lexical.Host
