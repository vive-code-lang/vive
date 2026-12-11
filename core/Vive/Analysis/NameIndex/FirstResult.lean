-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex

namespace Vive.Analysis.NameIndex

/-- Read the first named entry or the first error, whichever occurs earlier.
    An unnamed entry stays available for other searches. -/
abbrev firstResult {ε α : Type} (key : α → Option String) (entries : List (Except ε α)) :
    NameIndex (Except ε (Option α)) :=
  ⟨fun n => entries.findSomeM? fun e => do
    let a ← e
    return if key a == some n then some a else none⟩

private structure Index (ε α : Type) where
  names : Std.HashMap String α := {}
  missing : Except ε (Option α) := .ok none

/-- Folding from the right lets an error hide exactly the later entries. -/
private def Index.insert (key : α → Option String) (entry : Except ε α) (idx : Index ε α) : Index ε α :=
  match entry with
  | .error e => {missing := .error e}
  | .ok a => match key a with
    | none => idx
    | some k => {idx with names := idx.names.insert k a}

private def prepared {ε α : Type} (key : α → Option String) (entries : List (Except ε α)) :
    NameIndex (Except ε (Option α)) :=
  let idx := entries.foldr (Index.insert key) {}
  ⟨fun name => (idx.names[name]?).elim idx.missing fun a => .ok (some a)⟩

@[csimp] private theorem firstResult_eq : @firstResult = @prepared := by
  funext ε α key entries
  unfold firstResult prepared
  congr 1
  funext name
  induction entries with
  | nil => simp [pure,Except.pure]
  | cons entry rest ih =>
    simp only [List.foldr_cons,List.findSomeM?,bind,Except.bind,pure,Except.pure] at ih ⊢
    cases entry with
    | error e => simp [Index.insert]
    | ok a =>
      cases h : key a with
      | none => simpa [Index.insert,h] using ih
      | some k =>
        by_cases eq : k = name <;> simp [Index.insert,Std.HashMap.getElem?_insert,h,eq] at *
        exact ih

end Vive.Analysis.NameIndex
