-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar
import Vive.Compiler.Coverage.File

/-! Check one sentence of the input edition for an admitted source. Logical
files can contain both authored Surface forms and raw Core procedures. Count
both using the compiler's retained catalog, including generic local bodies. -/
namespace Census
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open ViveProofs.Grammar
open Vive.JsonOutput (Value encode object)

private def names (profile : Profile) : String :=
  match profile with
  | .value => "value"
  | .mixed => "mixed"
  | .logical => "logical"

private def sentence (input : Coverage.FileInput) (catalog : Catalog) (ebnf text : String) : Value := Id.run do
  let profile := Profile.ofText text
  let mut retained := 0
  let mut raw := 0
  let mut unknown := 0
  for q in input.program.procs do
    if q.decl.origin != input.root || !Typing.body q then continue
    match catalog q.decl.name with
    | .ok (some _) => retained := retained + 1
    | .ok none => raw := raw + 1
    | .error _ => unknown := unknown + 1
  let fields := [("profile",encode (names profile)),("retained",encode retained),
                 ("rawCore",encode raw),("unknown",encode unknown)]
  if (profile matches .logical) && retained == 0 && unknown == 0 then
    return object (fields ++ [("status",encode (if raw == 0 then "no bodies" else "raw Core"))])
  let verdict := match readEdition ebnf with
    | .error why => [("status",encode "invalid edition"),("reason",encode why)]
    | .ok edition =>
      match recognize edition.rules "program" input.root text profile with
      | .ok _ => [("status",encode "recognized")]
      | .error why => [("status",encode "unrecognized"),("reason",encode why)]
  return object (fields ++ verdict)

def grammar (input : Coverage.FileInput) : IO Value := do
  let ebnf ← IO.FS.readFile "surface/spec/grammar.ebnf"
  match input.evidence with
  | .standalone (some files) =>
    let catalog := fileCatalog files input.program
    let some source := files.sourceTexts.lookup input.root
      | throw (IO.userError s!"missing source at {input.root}")
    return sentence input catalog ebnf source
  | .client catalog =>
    return sentence input catalog ebnf (← IO.FS.readFile input.root)
  | _ => throw (IO.userError "expected source files or a client catalog")
end Census
