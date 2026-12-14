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

/-- A closing row points to Core's block reader. Choosing it first
    avoids charting a physical slot list as a logical signature. -/
private def closingRow (text : String) :=
  (rows text).any fun row =>
    (Vive.Source.RowHead.dropPrefix? row.toSubstring.trimLeft "end").any fun tail =>
      let rest := tail.trimLeft
      rest.isEmpty || rest.front == '#' || rest.front == '/'

def Reference.read (r : Reference s c) (path text : String) (ctx : Context := {}) :
    Result (Certificate r path text ctx) :=
  let logical := fun _ : Unit =>
    (Grammar.recognize r.rules "program" path text ctx.profile).toOption.map fun d =>
      Certificate.surface (r := r) d.down
  let composed := fun _ : Unit =>
    letI := document r.closed r.envelope r.storage path text ctx
    if h : Document r.closed r.storage path text ctx then some (Certificate.composed h) else none
  let found := if closingRow text then composed () <|> logical () else logical () <|> composed ()
  match found with
  | some cert => .ok cert
  | none => .error s!"{path}: no Surface or composed grammar derivation"

theorem Reference.read_iff (r : Reference s c) :
    (r.read path text ctx).isOk ↔ Program r.rules r.storage.rules path text ctx := by
  constructor
  · intro ok
    cases eq : r.read path text ctx with
    | error e => rw [eq] at ok; cases ok
    | ok d => exact d.program
  · intro p
    unfold Reference.read
    dsimp only
    cases eq : Grammar.recognize r.rules "program" path text ctx.profile with
    | ok v =>
      cases closingRow text <;> by_cases h : Document r.closed r.storage path text ctx <;>
        simp [h,Except.toOption] <;> rfl
    | error e =>
      have no : ¬ Sentence r.rules "program" path text ctx.profile :=
        mt (Grammar.recognize_iff r.closed _).mpr (by simp [eq,Except.isOk,Except.toBool])
      have has := (document_iff r.closed r.envelope r.storage).mpr (p.resolve_left no)
      cases closingRow text <;> simp [has,Except.toOption] <;> rfl

end ViveProofs.CoreSyntax.Composition
