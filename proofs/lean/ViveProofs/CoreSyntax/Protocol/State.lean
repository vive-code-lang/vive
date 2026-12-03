-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.GrantSyntax
import ViveProofs.CoreSyntax.Header.Clauses

/-! The source spellings of publication states, settlement states
    and cut sides invert their respective readers. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.GrantSyntax
open Vive.Core.IR (Grants GrantSide)
open Vive.Channel (Rights)

theorem import_iff : Library.requireImport lib imports = .ok () ↔ lib ∈ imports := by
  unfold Library.requireImport
  split <;> simp_all

private theorem spelling {cases_ : List α} {value : α} {text : String} (ok : named what name cases_ text = .ok value) :
    text = name value := by
  unfold named at ok
  cases found : cases_.find? (name · == text) with
  | none => simp [found] at ok
  | some x =>
    simp [found] at ok
    have h := List.find?_some (p := fun x => name x == text) found
    rw [ok] at h
    exact (eq_of_beq h).symm

theorem publication_iff : publication text = .ok p ↔ text = publicationName p := by
  constructor
  · exact spelling
  · rintro rfl; cases p <;> rfl

theorem transaction_iff : transaction text = .ok p ↔ text = transactionName p := by
  constructor
  · exact spelling
  · rintro rfl
    cases p with
    | live phase => cases phase <;> rfl
    | empty | settled => rfl

theorem side_iff : side text = .ok s ↔ text = sideName s := by
  constructor
  · exact spelling
  · rintro rfl; cases s <;> rfl

theorem optional {v : Option α} {spell : α → String} {read : String → Except String α}
    (each : ∀ w x, read w = .ok x ↔ w = spell x) :
    (inp : Option String).mapM read = .ok v ↔ inp = v.map spell := by
  cases inp <;> cases v <;> simp [Option.mapM,Header.bind_iff,each,pure,Except.pure]

def need (imports : List Library) (lib : Library) (state : Option α) := state.isSome → lib ∈ imports

def channel (imports : List Library) (ends : Rights) := ends.tx || ends.rx → Library.channel ∈ imports

def Available (imports : List Library) (ends : Rights) (pub : Option α) (txn : Option β) :=
  channel imports ends ∧ need imports .publication pub ∧ need imports .transaction txn

def Required (imports : List Library) (g : Grants) := Available imports g.ends g.publication g.transaction

def endpointWords (ends : Rights) := (if ends.tx then ["@tx"] else []) ++ (if ends.rx then ["@rx"] else [])

def tagged (marker : String) (state : Option String) := state.toList.map (marker ++ ·)

def listing (ends : Rights) (pub txn : Option String) :=
  endpointWords ends ++ tagged "@pub:" pub ++ tagged "@txn:" txn

theorem grantWords_eq (g : Grants) : grantWords g = listing g.ends (g.publication.map publicationName) (g.transaction.map transactionName) := by
  unfold grantWords listing tagged endpointWords
  cases g.publication <;> cases g.transaction <;> rfl

end ViveProofs.CoreSyntax.Protocol

