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

/-- Every public declaration reserves its name. A saved signature can fail
    to decode without preventing a client from selecting other declarations. -/
structure Catalog where
  access : Access := {}
  procedures : Std.HashMap String (Except String Procedure) := {}
  nominals : Std.HashMap String (Except String Nominal) := {}
  nominalOrder : Array String := #[]
  deriving Inhabited

def Catalog.ofInterface (i : Core.Declarations.Interface) : Catalog :=
  { procedures := Std.HashMap.ofList (i.procedures.map fun p => (p.name,.ok p))
    nominals := Std.HashMap.ofList (i.nominals.map fun n => (n.name,.ok n))
    nominalOrder := (i.nominals.map (·.name)).toArray }

def Catalog.findProcedure (c : Catalog) (name : String) : Except String Procedure := do
  let some p := c.procedures[name]? | throw s!"{name}: no public Core procedure with this name"
  p.mapError fun why => s!"{name}: {why}"

def Catalog.findNominal (c : Catalog) (name : String) : Except String Nominal := do
  let some n := c.nominals[name]? | throw s!"{name}: no public Core nominal with this name"
  n.mapError fun why => s!"{name}: {why}"

inductive ResultShape where
  | words (okWidth errWidth : Nat)
  | single (okSingleton errSingleton : Option Nat)
  | variant (arms : Alternatives)
  deriving Inhabited, Repr

end Vive.Surface.Provider
