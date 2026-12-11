-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Formal

namespace Vive.Surface.Provider

abbrev Formal := Core.Declarations.Formal

def hasLoan (f : Formal) := f.loanFrom.isSome || f.loanFromAny?.isSome || f.pairedFrom?.isSome

@[inline] def liveOn (f : Formal) (success : Bool) := if success then f.ok else f.err

/-- A physical input belongs in the payload only if Source transferred it. -/
@[inline] def outputOn (f : Formal) (success : Bool) (taken : Bool := false) :=
  liveOn f success && (!f.entry || taken)

abbrev Alternatives := Array (String × Array Core.Ty)

/-- Payload positions are in constructor order. Owners may come from
    surviving takes. A singleton word needs no physical output. -/
structure EdgePlan where
  outputs : Array Nat := #[]
  singleton : Option Nat := none
  deriving Inhabited, Repr

structure StoredVariant where
  slot : Nat
  ty : Core.Ty
  arms : Alternatives
  copyable : Bool
  deriving Inhabited, Repr

/-- The Source parent input and the two Core positions of its loan.
    The output is a word reference or an anchored nominal. -/
structure ResidentPlan where
  role : String
  parentInput : Nat
  reference : Nat
  output : Nat
  deriving Inhabited, Repr

/-- Source arguments are indexed in authored order; Core actuals are in formal order.
    Each ordinary exit keeps its own occupancy, payload and possible custody changes. -/
structure CallPlan where
  callee : String
  formals : Array Formal := #[]
  inputs : Array Nat := #[]
  /-- Checked call-scoped references opened over the original Source owners. -/
  ownerViews : Array Nat := #[]
  /-- Call-scoped readonly references to snapshots of typed scalar inputs,
      resident mappings, and checked owner-operation mappings. -/
  wordViews : Array Nat := #[]
  resident : Option ResidentPlan := none
  /-- Copy this provider output and end the element loan before publication. -/
  copiedWord : Option Nat := none
  ok : EdgePlan := {}
  err : EdgePlan := {}
  stored : Option StoredVariant := none
  deriving Inhabited, Repr

abbrev Plans := Std.HashMap String CallPlan

def CallPlan.edge (p : CallPlan) (success : Bool) := if success then p.ok else p.err

end Vive.Surface.Provider
