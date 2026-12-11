-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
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

/-- A file already supplies typed declarations. Decode a saved row only if
    the caller selects its signature or follows a reference to its nominal. -/
inductive PublicDecl (α : Type) where
  | checked (value : α)
  | saved (read : Thunk (Except String α))

def PublicDecl.read (name : String) : PublicDecl α → Except String α
  | .checked value => .ok value
  | .saved row => row.get.mapError fun why => s!"{name}: {why}"

/-- Every public declaration reserves its name. A saved signature can fail
    to decode without preventing a client from selecting other declarations. -/
structure Catalog where
  access : Access := {}
  procedures : Std.HashMap String (PublicDecl Procedure) := {}
  nominals : Std.HashMap String (PublicDecl Nominal) := {}
  nominalOrder : Array String := #[]
  deriving Inhabited

def Catalog.ofInterface (i : Core.Declarations.Interface) : Catalog :=
  { procedures := Analysis.toMap i.procedures fun p => (p.name,.checked p)
    nominals := Analysis.toMap i.nominals fun n => (n.name,.checked n)
    nominalOrder := (i.nominals.map (·.name)).toArray }

def Catalog.findProcedure (c : Catalog) (name : String) : Except String Procedure := do
  let some p := c.procedures[name]? | throw s!"{name}: no public Core procedure with this name"
  p.read name

def Catalog.findNominal (c : Catalog) (name : String) : Except String Nominal := do
  let some n := c.nominals[name]? | throw s!"{name}: no public Core nominal with this name"
  n.read name

inductive ResultShape where
  | words (okWidth errWidth : Nat)
  | single (okSingleton errSingleton : Option Nat)
  | variant (arms : Alternatives)
  deriving Inhabited, Repr

end Vive.Surface.Provider
