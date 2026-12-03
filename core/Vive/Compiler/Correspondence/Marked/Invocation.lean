-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Counted.Reader
import Vive.Compiler.Correspondence.Marked.Series.Reader

/-! The local contract of a marked worker is its ordinary source body
or its initial and recurring counted phases. The reader records the
chosen contract, its derivation from the declaration and its validity
at both kinds of observation. -/
namespace Vive.Compiler.Correspondence.Marked.Invocation
open Core Reference

inductive Meaning where
  | body (procedure : Body.Procedure)
  | series (ps : List Body.Procedure)
  | counted (positions : Counted.Positions) (plan : Counted.Plan)

def Meaning.Read (c : Expression.Source) (decls : List Record) : Meaning → Prop
  | .body procedure => ∃ mode, Body.read c decls mode = .ok procedure
  | .series ps => Series.read c decls = .ok ps
  | .counted positions plan => Counted.read c decls positions = .ok plan

def Meaning.Conforms (meaning : Meaning) (env : Tape) (point : Observation) : Prop :=
  match meaning with
  | .body procedure => procedure.Conforms env point
  | .series ps => Series.Performs point ps env.initial env.calls
  | .counted _ plan => Counted.Performs plan point true env.initial env.calls

inductive Certificate (c : Expression.Source) (q : CheckedProc) : Scope → Type where
  | series (cert : Series.Certificate c q scope) : Certificate c q scope
  | body (cert : Body.Certificate c q scope) : Certificate c q scope
  | counted (cert : Counted.Certificate c p q) : Certificate c q (some p)

def Certificate.meaning : Certificate c q scope → Meaning
  | .body direct => .body direct.body
  | .series proof => .series proof.plan
  | .counted cycle => .counted cycle.location.positions cycle.plan

def Certificate.method : Certificate c q scope → String
  | .series .. => "series"
  | .body .. => "body"
  | .counted .. => "counted"

private def fallback (c : Expression.Source) (q : CheckedProc) (why : String) :
    (scope : Scope) → Result (Certificate c q scope)
  | none => .error why
  | some p => do
    let some loc := Counted.propose q | throw why
    let cycle ← (Counted.certifyAt c p q loc).mapError fun e => s!"{why}. At the loop head, {e}"
    return .counted cycle

private def direct (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) : Result (Certificate c q scope) :=
  match Body.certifyAt c q scope .expanded with
  | .ok cert => .ok (.body cert)
  | .error e =>
    match fallback c q e scope with
    | .ok cert => .ok cert
    | .error why => (Body.phases c q scope why).map .body

def certify (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) : Result (Certificate c q scope) :=
  match Series.certify c q scope with
  | .ok cert => .ok (.series cert)
  | .error _ => direct c q scope

theorem Certificate.read (cert : Certificate c q scope) : cert.meaning.Read c scope.records := by
  cases cert with
  | body direct => exact ⟨_,direct.parsed⟩
  | counted loop => exact loop.parsed
  | series proof => exact proof.parsed

variable {policy : RunPolicy}

theorem Certificate.conforms (cert : Certificate c q scope) (size : args.size = q.decl.args.length)
    (body : Observes p policy oracle q 0 (entrySlots q args) m h trace point n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    cert.meaning.Conforms ⟨entrySlots q args,trace⟩ point := by
  cases cert with
  | body direct => exact direct.conforms size body included
  | series proof => exact proof.performs size body included
  | counted cycle =>
    rcases included with impossible | same
    · contradiction
    · cases Option.some.inj same
      exact cycle.performs size body

end Vive.Compiler.Correspondence.Marked.Invocation
