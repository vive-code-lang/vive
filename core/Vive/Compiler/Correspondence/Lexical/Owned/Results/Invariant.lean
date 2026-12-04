-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Solver

/-!
# Proposing an interval invariant at a lexical loop header

The candidate predicates come from the enclosing declared
results. Each must be justified by the incoming captured value.
A rejected handoff removes the candidates it failed to preserve.
Every accepted invariant has the full entry and backedge proofs.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

inductive Gap where
  | message (why : String)
  | remaining (weaker : Profile Place)

def Gap.text : Gap → String
  | .message why => why
  | .remaining _ => "unresolved loop handoff"

abbrev Attempt := Except Gap

def kinds (rs : Contract) : List Kind :=
  ((rs.output true ++ rs.output false).flatten.flatten.map Fact.kind).eraseDups

private def locate (slots : List Atom) (t : Atom) : Option Place :=
  if let some i := slots.findIdx? (fun x => decide (x = t)) then some (.slot i)
  else match t with
    | .field parent i => (locate slots parent).map (.field · i)
    | .deref parent => (locate slots parent).map .deref
    | _ => none

private def captured (slots : List Atom) (profile : Profile Atom) : Profile Place :=
  let project (f : Fact Atom) := (locate slots f.term).map fun p => Fact.mk p f.kind
  profile.filterMap fun fmt => fmt.mapM fun row => row.mapM project

def suggest (k : Knowledge) (xs : Marked.SavedInputs) (rs : Contract) : Profile Place :=
  let kinds := kinds rs
  let facts := gather k.assumptions
  let tests := Extras facts k.tests
  let inherited := captured xs.values k.assumptions
  inherited ++ xs.values.zipIdx.flatMap fun (t,i) =>
    let extra := match t with
      | .literal w => [Kind.word (.fixed w)]
      | _ => (facts.find? (fun f => decide (f.term = t))).map Fact.kind |>.toList
    let possible := (.word .word :: extra ++ kinds).eraseDups
    let options := choices (Format.only t .vacant) k.assumptions
    let accepts := fun kind => if options.isEmpty then direct facts tests ⟨t,kind⟩
      else solve k.tests (Format.only t kind) facts options
    (possible.filter accepts).map (Format.only (.slot i))

def ensure (k : Knowledge) (values : Nat → Atom) (profile : Profile Place) (at_ : String) :
    Attempt (PLift (Entails k values profile)) :=
  if ok : covers k values profile then .ok ⟨covered ok⟩
  else
    let parts := instantiate values profile
    let reason := parts.find? fun fmt => !works k fmt
    .error (.message s!"{at_}: unresolved {reprStr reason}")

def handoff (k : Knowledge) (values : Nat → Atom) (profile : Profile Place) :
    Attempt (PLift (Entails k values profile)) :=
  if ok : covers k values profile then .ok ⟨covered ok⟩
  else .error (.remaining (profile.filter fun f => covers k values [f]))

variable {sigs : Contracts} {rules : Rules} {xs : Marked.SavedInputs}

def Try (sigs : Contracts) (rules : Rules) (name : String) (turn : Option (Profile Place)) (k : Knowledge) (plan : Protocol) :=
  Attempt (PLift (Safe sigs rules name turn k plan))

def establish (visit : ∀ profile, Try sigs rules name (some profile) (.initial profile) (Exact.round xs fn))
    (fuel : Nat) (profile : Profile Place) : Try sigs rules name turn k (.enter xs fn) := do
  let ⟨start⟩ ← ensure k (slot xs.values) profile "loop entry"
  match visit profile with
  | .ok child => return ⟨.enter start child.down⟩
  | .error (.message msg) => throw (.message msg)
  | .error (.remaining simpler) =>
    match fuel with
    | 0 => throw (.message "no inductive loop profile")
    | fuel+1 => establish visit fuel simpler

end Vive.Compiler.Correspondence.Lexical.Owned.Results
