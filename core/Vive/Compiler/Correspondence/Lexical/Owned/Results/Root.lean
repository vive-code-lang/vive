-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Header
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Check

/-!
# A local result guarantee under arbitrary supplied replies

When the protocol itself establishes the declared output, the
root has a local contract. The other workers can supply any
replies. If the root calls itself, the proof checks the input
profile at that recursive invocation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def only (name : String) (rule : Contract) : Rules := fun key => if key = name then rule else empty

attribute [local simp] Rules.before Rules.after only

theorem Ready.single (cert : Ready p (only name spec) name) : Valid p (only name spec) := by
  intro key
  by_cases eq : key = name
  · subst key; exact .inl cert.at_
  · right
    intro owner ok result
    simp [eq,empty,Agrees,Profile.holds]

private theorem any (retained : (p.definition name).isSome) : Supplied p supply (only name spec) owner := by
  intro key _ _ _ _ _ _ _ ext _ _
  have distinct : key ≠ name := by intro eq; subst key; simp [ext] at retained
  simp [distinct,empty,Agrees,Profile.holds]

theorem Ready.local_ (cert : Ready p (only name spec) name) (retained : (p.definition name).isSome)
    (args : Agrees spec.input owner xs) (run : Exact.Produces p supply name xs m h bit out n k) :
    Agrees (spec.output bit) owner out := by
  simpa using cert.single.produces (any retained) (by simpa using args) run

def readRoot (p : Exact.Program) (name : String) : Core.Result (Certificate p name) :=
  match hit : p.source name with
  | none => .error "missing lexical value definition"
  | some src => do
    let head ← header p.records src
    let use (typed : Bool) : Core.Result (Certificate p name) := do
      let ⟨valid⟩ ← inspect p (only name (head.spec typed)) name
      let proof : Verified p name (head.spec typed) unrestricted := fun {_ _ _ _ _ _ _ _ _ _} _ xs out =>
        valid.local_ (p.value (by simp [hit])) xs out
      return ⟨src,hit,head,typed,proof⟩
    match use false with | .ok c => return c | .error _ => use true

end Vive.Compiler.Correspondence.Lexical.Owned.Results
