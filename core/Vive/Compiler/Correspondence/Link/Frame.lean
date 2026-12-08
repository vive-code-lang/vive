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

/-- An edit may move source positions while preserving the ordered
    instructions and the storage contract at each call and return. -/
def sameCode (a b : Proc) (x y : Array Instr) : Bool :=
  a.body.map Line.words == b.body.map Line.words &&
    decide (SameFrame a b ∧ x = y)

end Vive.Compiler.Correspondence.Link
