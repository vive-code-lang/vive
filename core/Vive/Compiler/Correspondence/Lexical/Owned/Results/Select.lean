-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Families
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Width
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Providers

/-!
# Selecting the supplier assumptions of a result proof

The local and family checkers first attempt the declared result
under arbitrary opaque responses. They can then use the supplied
physical word roles or the nominal payload from the retained
prototype. The certificate records the precise response contract
and whether declared parameter shapes are required on entry.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

structure Selection (p : Exact.Program) (names : List String) (name : String) where
  mode : Assumption
  provider : Rules
  chosen : provider = expected mode p names
  proof : Certificate p name provider
  width : Fits proof.header (p.contracts name)

private def issue (mode : Assumption) (proof : Certificate p name provider) (chosen : provider = expected mode p names) :
    Core.Result (Selection p names name) :=
  if width : Fits proof.header (p.contracts name) then .ok ⟨mode,provider,chosen,proof,width⟩
  else .error "result positions disagree with the declaration"

def select (p : Exact.Program) (names : List String) (name : String) : Core.Result (Selection p names name) :=
  match certify p names name with
  | .ok r => issue .arbitrary r rfl
  | .error _ =>
    let basic := table p names false
    match family p names name (lookup basic) with
    | .ok r => issue .carriers r rfl
    | .error _ =>
      let signatures := table p names true
      match family p names name (lookup signatures) with
      | .error why => .error why
      | .ok r => issue .signatures r rfl

def Selection.requirements (cert : Selection p names name) (supplied : Supply σ) (θ : Nominal) :=
  Supplied p supplied (expected cert.mode p names) θ

theorem Selection.payload (cert : Selection p names name) (input : cert.proof.inputs θ args)
    (response : cert.requirements supplied θ) (run : Exact.Produces p supplied name args m h true out n k) :
    cert.proof.accepts θ out := by
  refine cert.proof.result input ?_ run
  rw [cert.chosen]
  exact response

theorem Selection.any (cert : Selection p names name) (any : cert.mode = .arbitrary) :
    cert.requirements supplied θ := by
  unfold requirements
  rw [any]
  exact unconstrained

end Vive.Compiler.Correspondence.Lexical.Owned.Results
