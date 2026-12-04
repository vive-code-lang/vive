-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Batch
import ViveProofs.Libraries.Authored.Guarantee

/-! A functional rule describes the complete input and the expected
    return of a selected procedure. Its proof supplies either a
    counted exact result or a finite return with a postcondition. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

open Reference.Library.Adapter
variable {lib : Inventory files} {q : Query lib}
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

structure Certificate (q : Query lib) (r : Rule) where
  selected : Selected q
  proof : r.guarantee.Proof r.spec selected.graph selected.proc

def Rule.inspect? (r : Rule) (a : Selected q) : Option (Certificate q r) :=
  (r.read? a.graph a.proc).map (Certificate.mk a)
def Rule.certify (r : Rule) (q : Query lib) : Result (Certificate q r) := do
  let s ← select q
  let some c := r.inspect? s | throw s!"{q.inst.spelling}: selected body does not match {r.meaning.model}"
  return c

def Certificate.cost? (c : Certificate q r) := r.guarantee.cost? c.proof
theorem Certificate.executed (c : Certificate q r) (x : r.Input) : r.guarantee.runs c.proof (r.spec x) :=
  r.guarantee.executed c.proof x
theorem Certificate.returns (c : Certificate q r) (x : r.Input) :
    (r.guarantee.expectation (r.spec x)).run c.selected.graph c.selected.proc :=
  r.guarantee.observes c.proof x

/-- Bind a typed functional contract to a public declaration and its concrete type tuple. -/
structure Worker (lib : Inventory files) (name : String) (types : List Ty) (r : Rule) where
  query : Query lib
  requested : lib.query name types=.ok query
  certificate : Certificate query r
def Worker.read (lib : Inventory files) (name : String) (types : List Ty) (r : Rule) : Result (Worker lib name types r) :=
  match h : lib.query name types with
  | .error err => .error err
  | .ok q => (r.certify q).map (Worker.mk q h)

def Worker.both {I : Bool → Type} (f : (b : Bool) → Result (I b)) : Result ((b : Bool) → I b) := do
  let left ← f false
  let right ← f true
  return fun | false => left | true => right

def Worker.runs (w : Worker lib name types r) (x : r.guarantee.Statement) :=
  r.guarantee.runs w.certificate.proof x
theorem Worker.executes (w : Worker lib name types r) (x : r.Input) : w.runs (r.spec x) := w.certificate.executed x

abbrev Registry := (name : String) → (types : List Ty) → Option Rule
def chooseRule (registry : Registry) (q : Query lib) := registry q.proc.sourceName q.types

inductive Assessment (q : Query lib) : Type 1 where
  | unavailable (reason : String)
  | open_ (s : Selected q)
  | mismatch (s : Selected q) (rule : Rule)
  | proved (rule : Rule) (cert : Certificate q rule)
def assess (r : Registry) (a : Answer lib) : Assessment a.1 :=
  match a.2 with
  | .error e => .unavailable e
  | .ok s => match chooseRule r a.1 with
    | none => .open_ s
    | some m => match m.inspect? s with
      | none => .mismatch s m
      | some cert => .proved m cert
def Assessment.verified : Assessment q → Bool | .proved .. => true | _ => false
theorem certifies (r : Registry) (a : Answer lib) (ok : (assess r a).verified) :
    ∃ m, chooseRule r a.1=some m ∧ Nonempty (Certificate a.1 m) := by
  unfold assess at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i m e
  split at ok
  · contradiction
  · rename_i cert h; exact ⟨m,e,⟨cert⟩⟩

end ViveProofs.Libraries.Authored
