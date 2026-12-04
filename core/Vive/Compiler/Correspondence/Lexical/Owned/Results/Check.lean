-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Invariant

/-!
# Deriving a lexical profile proof

The checker follows the source protocol and establishes a role
profile at each call and return. Captured values receive proposed
profiles which are checked both on entry and at the backedge.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)
open Core (Result)

private def cases_ {claim : Bool → Prop} (f : ∀ b, Attempt (PLift (claim b))) : Attempt (PLift (∀ b, claim b)) := do
  let ⟨yes⟩ ← f true
  let ⟨no⟩ ← f false
  return ⟨by intro b; cases b <;> assumption⟩

private def derive (sigs : Contracts) (rules : Rules) (name : String) (turn : Option (Profile Place)) (k : Knowledge)
    (plan : Protocol) : Try sigs rules name turn k plan := do
  match plan with
  | .free => return ⟨.free⟩
  | .unsupported _ => return ⟨.unsupported⟩
  | .returns bit bs =>
    let ⟨ok⟩ ← ensure k (lane (Exact.outputs (sigs name) bit bs)) ((rules name).output bit) "result"
    return ⟨.returns ok⟩
  | .call target bs fn =>
    let ⟨args⟩ ← ensure k (lane (Exact.inputs sigs target bs)) (rules.request target) "call"
    let branches := fun b => derive sigs rules name turn (k.after (rules.reply target b)) (fn b)
    if release : target = .release then
      let ⟨tail⟩ ← branches true
      return ⟨.call args (by intro b h; rw [h release]; exact tail)⟩
    let ⟨children⟩ ← cases_ branches
    return ⟨.call args (fun b _ => children b)⟩
  | .test t fn =>
    let branches := fun b => derive sigs rules name turn (k.test t b) (fn b)
    match h : predicted k t with
    | some yes =>
      let ⟨tail⟩ ← branches yes
      return ⟨.test (by intro b can; rw [can.agrees h]; exact tail)⟩
    | none =>
      let ⟨children⟩ ← cases_ branches
      return ⟨.test (fun b _ => children b)⟩
  | .enter xs fn =>
    let profile := suggest k xs (rules name)
    establish (fun ps => derive sigs rules name (some ps) (.initial ps) (fn (Exact.homes xs.values.length))) profile.length profile
  | .again bs =>
    match turn with
    | none => throw (.message "missing recurrent profile")
    | some profile =>
      let ⟨back⟩ ← handoff k (slot (Exact.nextBindings bs)) profile
      return ⟨.again back⟩

def check (sigs : Contracts) (rules : Rules) (name : String) (turn : Option (Profile Place)) (k : Knowledge)
    (plan : Protocol) : Result (PLift (Safe sigs rules name turn k plan)) :=
  (derive sigs rules name turn k plan).mapError Gap.text

def inspect (p : Exact.Program) (rules : Rules) (name : String) : Result (PLift (Ready p rules name)) := do
  match found : p.plan name with
  | none => return ⟨by intro _ h; rw [found] at h; contradiction⟩
  | some plan =>
    let ⟨proved⟩ ← check p.contracts rules name none (.initial (rules name).input) plan
    return ⟨by intro _ h; cases Option.some.inj (found.symm.trans h); exact proved⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results
