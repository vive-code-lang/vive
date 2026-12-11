-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive.Header
import Vive.Surface.Package.Collect
import Vive.Surface.Declarations

/-! Load a package interface. Required source definitions pass through
    the same parser and declaration collector as local definitions. -/
namespace Vive.Surface.Package
open Lean

/-- Read a required definition using the ordinary Source parser and checker. -/
def Interface.readRequired (m : Interface) (row : Json) : Result Interface := do
  unless (← row.getObjValAs? String "origin") == m.origin do
    throw "package scheme origin disagrees with its logical module"
  let source ← row.getObjValAs? String "source"
  let unit ← parseModule m.path source .source
  let d ← schemeHeader m.path unit
  unless d.name.text == (← row.getObjValAs? String "name") do
    throw "package scheme name disagrees with its definition"
  m.bindScheme d
  m.collect unit m.path true source

def Interface.fromApi (j : Json) : Result Interface := do
  let base ← baseFromApi j
  let functions ← j.getObjValAs? (Array Json) "functions"
  let mut m ← functions.foldlM Interface.readMember base
  if let .ok value := j.getObjVal? "sourceSchemes" then
    let rows ← value.getArr?
    m ← rows.foldlM Interface.readRequired m
  if let .ok finalizers := j.getObjValAs? (Array Json) "privateFinalizers" then
    m ← finalizers.foldlM Interface.readFinalizer m
  return m

end Vive.Surface.Package
