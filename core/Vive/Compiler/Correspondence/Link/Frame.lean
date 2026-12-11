-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.IR.Program

namespace Vive.Compiler.Correspondence.Link
open Core

/-- Source parameter spellings and line numbers can change. A loan still
    names the same argument positions, in the same order. -/
structure Place where
  ty : Ty
  entry : Bool
  success : Bool
  refusal : Bool
  byValue : Bool
  origin : Option (LoanOrigin Nat)
  brand : Option IR.FieldIdentity
  home : Option (Nat × Nat)
  deriving DecidableEq

def places (d : Proc) : List Place :=
  let index := (d.slots.map (·.name)).idxOf
  let yes := d.exitNames true
  let no := d.exitNames false
  let values := Std.HashSet.ofList d.valueInputs
  d.slots.map fun s => ⟨s.ty,s.live,yes.contains s.name,no.contains s.name,
    values.contains s.name,s.origins.map (·.map index),s.brand,s.placeHome⟩

abbrev SameFrame (a b : Proc) : Prop :=
  a.args.length = b.args.length ∧ places a = places b ∧
  a.requiredReadOnly = b.requiredReadOnly ∧ a.capabilities = b.capabilities ∧
  a.locals.toArray.map Slot.byteSource = b.locals.toArray.map Slot.byteSource

abbrev Renaming := String → String

def cABI (d : Proc) := (d.foreignMode,d.cCall?,d.firstOwnerEdit?,d.callbackPrefix)

/-- Native identities include the linked worker's positional restrictions,
    effects and outcome contract. A callback keeps its concrete arguments. -/
abbrev SameBoundary (rename : Renaming) (a b : Proc) : Prop :=
  cABI a = cABI b ∧ (a.providerEffect = b.providerEffect ∧ a.deadlockFree = b.deadlockFree) ∧
  b.callback = a.callback.map (fun (n,ts) => (rename n,ts))

/-- Callee identity of a checked frame instruction. -/
def target : Instr → Option String
  | .step (.call n ..) .. => some n
  | _ => none

end Vive.Compiler.Correspondence.Link
