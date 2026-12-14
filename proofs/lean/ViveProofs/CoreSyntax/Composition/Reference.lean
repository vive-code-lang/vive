-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Grammar

/-! Link the two maintained grammars and recognize a complete input
    in its original Surface profile or by a covering composition. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rules Closed Sentence)
open Vive.Core (Result)

structure Reference (surface core : String) where
  rules : Rules
  original : Grammar.read surface = .ok rules
  envelope : Envelope rules
  storage : Ebnf.Reference core

def link (surface core : String) : Result (Reference surface core) := do
  match eq : Grammar.read surface with
  | .error e => .error e
  | .ok g =>
    let forms ← envelope g
    let c ← Ebnf.link core
    return ⟨g,eq,forms.down,c⟩

theorem Reference.closed (r : Reference s c) : Closed r.rules := (Grammar.read_sound r.original).1

inductive Certificate (r : Reference s c) (path text : String) (ctx : Context) where
  | surface (h : Sentence r.rules "program" path text ctx.profile)
  | composed (h : Document r.closed r.storage path text ctx)

theorem Certificate.program (v : Certificate r path text ctx) : Program r.rules r.storage.rules path text ctx := by
  cases v with
  | surface h => exact .inl h
  | composed h => exact .inr ((document_iff r.closed r.envelope r.storage).mp h)

def Reference.read (r : Reference s c) (path text : String) (ctx : Context := {}) :
    Result (Certificate r path text ctx) :=
  match Grammar.recognize r.rules "program" path text ctx.profile with
  | .ok d => .ok (.surface d.down)
  | .error _ =>
    letI := document r.closed r.envelope r.storage path text ctx
    if h : Document r.closed r.storage path text ctx then .ok (.composed h)
    else .error s!"{path}: no Surface or composed grammar derivation"

theorem Reference.read_iff (r : Reference s c) :
    (r.read path text ctx).isOk ↔ Program r.rules r.storage.rules path text ctx := by
  constructor
  · intro ok
    cases eq : r.read path text ctx with
    | error e => rw [eq] at ok; cases ok
    | ok d => exact d.program
  · intro p
    unfold Reference.read
    cases eq : Grammar.recognize r.rules "program" path text ctx.profile with
    | ok _ => rfl
    | error _ =>
      rcases p with ok | ok
      · have t := (Grammar.recognize_iff r.closed _).mpr ok
        rw [eq] at t
        cases t
      · have t := (document_iff r.closed r.envelope r.storage).mpr ok
        simp [t]; rfl

end ViveProofs.CoreSyntax.Composition
