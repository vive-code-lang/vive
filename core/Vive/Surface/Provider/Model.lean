-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Interface

namespace Vive.Surface.Provider

abbrev Formal := Core.Declarations.Formal
abbrev Procedure := Core.Declarations.Procedure
abbrev Nominal := Core.Declarations.Nominal

structure Access where
  outcomes : Bool := true
  bytes : Bool := true
  mutableBytes : Bool := true
  spans : Bool := true
  hosts : Bool := true
  deriving Inhabited, Repr

/-- Only public declarations in the checked provider interface are visible. -/
structure Catalog where
  access : Access := {}
  procedures : Std.HashMap String Procedure := {}
  nominals : Std.HashMap String Nominal := {}
  nominalOrder : Array String := #[]
  procedureErrors : Std.HashMap String String := {}
  nominalErrors : Std.HashMap String String := {}
  deriving Inhabited

def Catalog.ofInterface (i : Core.Declarations.Interface) : Catalog :=
  { procedures := Std.HashMap.ofList (i.procedures.map fun p => (p.name,p))
    nominals := Std.HashMap.ofList (i.nominals.map fun n => (n.name,n))
    nominalOrder := (i.nominals.map (·.name)).toArray }

def Catalog.findProcedure (c : Catalog) (name : String) : Except String Procedure := do
  if let some why := c.procedureErrors[name]? then throw s!"{name}: {why}"
  let some p := c.procedures[name]? | throw s!"{name}: no public Core procedure with this name"
  return p

def Catalog.findNominal (c : Catalog) (name : String) : Except String Nominal := do
  if let some why := c.nominalErrors[name]? then throw s!"{name}: {why}"
  let some n := c.nominals[name]? | throw s!"{name}: no public Core nominal with this name"
  return n

def hasLoan (f : Formal) := f.loanFrom.isSome || f.loanFromAny?.isSome || f.pairedFrom?.isSome

abbrev Alternatives := Array (String × Array Core.Ty)

inductive ResultShape where
  | words (okWidth errWidth : Nat)
  | single (okSingleton errSingleton : Option Nat)
  | variant (arms : Alternatives)
  deriving Inhabited, Repr

/-- Payload words either come from initially vacant formal slots or a declared singleton. -/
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

/-- Selected only from one real closed immutable-reference output frame. -/
structure ResidentPlan where
  role : String
  parentInput : Nat
  reference : Nat
  output : Nat
  deriving Inhabited, Repr

/-- One anchored-resident transport plan: which parent input, which resident
    input slot, and which reference/output words carry the anchored value. -/
structure AnchoredOperationPlan where
  role : String
  parentInput : Nat
  residentInput : Nat
  reference : Nat
  resident : Nat
  copiedWord : Option Nat := none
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
  /-- Anchored-resident transport, when this call consumes a resident anchor. -/
  anchored : Option AnchoredOperationPlan := none
  ok : EdgePlan := {}
  err : EdgePlan := {}
  stored : Option StoredVariant := none
  deriving Inhabited, Repr

def CallPlan.edge (p : CallPlan) (success : Bool) := if success then p.ok else p.err

end Vive.Surface.Provider
