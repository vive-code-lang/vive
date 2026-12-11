-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Reader
import Vive.Surface.Provider.Model

/-! Read the caller-visible portion of a saved checked declaration projection.
    The file loader uses the checked Lean interface directly. -/
namespace Vive.Surface.Provider

open Lean (Json toJson)
export Core.Declarations (typeOfJson)

def typeJson (t : Core.Ty) : Json := toJson (Core.Declarations.typeJson t)

def Catalog.ofJson (j : Json) : Except String Catalog := do
  let ps ← (← j.getObjVal? "procedures").getArr?
  let ns ← (← j.getObjVal? "nominals").getArr?
  let mut c : Catalog := {}
  for row in ps do
    let name ← row.getObjValAs? String "name"
    if c.procedures.contains name then throw s!"ambiguous Core procedure: {name}"
    c := {c with procedures := c.procedures.insert name (.saved (Thunk.mk fun _ => Core.Declarations.Procedure.ofJson row))}
  for row in ns do
    let name ← row.getObjValAs? String "name"
    unless Core.Declarations.validName name do throw "host schemas require nonempty Core declaration names"
    if c.nominals.contains name then throw s!"ambiguous Core nominal: {name}"
    c := {c with nominals := c.nominals.insert name (.saved (Thunk.mk fun _ => Core.Declarations.Nominal.ofJson row))
                 nominalOrder := c.nominalOrder.push name}
  return c

end Vive.Surface.Provider
