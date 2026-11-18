-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Host
import Vive.Surface.Provider
import Vive.Surface.Operations.Options

namespace Vive.Surface.Operations

/-- A projection group only infers the receiver of an explicitly named host getter.
    Its result type and guards still belong to the authored Surface signature. -/
private def projectionParameter (catalog : Provider.Catalog) (member : Token) : Except String ParamDecl := do
  let p ← catalog.findProcedure member.text
  let [host] := p.formals.filter (·.entry) | throw "a projection needs exactly one live input"
  let [output] := p.formals.filter (!·.entry) | throw "a projection needs exactly one fresh output"
  let .host (.record name) := host.ty | throw "the projection input must be a host record"
  unless validName host.name && host.valueInput? == some true && host.ok && host.err do
    throw "the host input must be a named value retained on both exits"
  unless output.ty == .word && output.ok && !output.err && output.valueInput? != some true do
    throw "the projection output must be a fresh success-only word"
  discard <| Host.schemas catalog #[name]
  discard <| Provider.bindCall catalog member.text #[] #[(host.name,host.ty)] (.words 1 0)
  return {name := {member with text := host.name}, mode := .view, type := some (.host {member with text := name})}

/-- Expand private getter groups before ordinary type and call elaboration. Every
    synthetic declaration keeps the authored member's position and the group's original span. -/
def expandProjections (path : String) (m : ParsedModule) (provider : Option Provider.Catalog) (options : Options := {}) :
    Except String ParsedModule := do
  unless m.declarations.any (fun d => d.value matches .projection ..) do return m
  let mut declarations := #[]
  for d in m.declarations do
    let .projection members result := d.value | declarations := declarations.push d; continue
    for member in members do
      unless options.hostProjections do failAt path member.toSite "S_LIBRARY" "projection groups require a checked Surface host provider"
      let some catalog := provider | failAt path member.toSite "S_LIBRARY" "projection groups require a checked Core provider"
      let param ← match projectionParameter catalog member with
        | .ok x => pure x
        | .error why => failAt path member.toSite "S_LIBRARY" why
      let fn : FunctionDecl := {params := #[param], result := some result}
      declarations := declarations.push {d with name := member, value := .function fn}
  return {m with declarations}

end Vive.Surface.Operations
