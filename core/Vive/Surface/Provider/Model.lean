-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Interface
import Vive.Surface.Provider.Plans

namespace Vive.Surface.Provider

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

inductive ResultShape where
  | words (okWidth errWidth : Nat)
  | single (okSingleton errSingleton : Option Nat)
  | variant (arms : Alternatives)
  deriving Inhabited, Repr

end Vive.Surface.Provider
