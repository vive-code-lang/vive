-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.ModuleGraph
import Vive.Surface.SyntaxJson
import Vive.Surface.Driver.Wire

/- Private research process. No disk reads, import resolution, lowering, or
   user-supplied syntax trees. Only the client owning this pipe can select
   complete declarations from its one live, immutable capture. -/
open Lean Vive.Surface

namespace DiagnosticStudy

structure Costs where
  parses : Nat := 0
  parsedBytes : Nat := 0
  parseNs : Nat := 0
  checks : Nat := 0
  checkedDecls : Nat := 0
  checkNs : Nat := 0
  deriving ToJson

structure Capture where
  id : Nat
  path : String
  source : String
  retained : Option ParsedModule
  costs : IO.Ref Costs

-- Keep pure compiler work inside its clock interval, including on native builds.
@[noinline] private def parseInput (path source : String) (graph : Bool) : IO (Except String ParsedModule) :=
  pure <| if graph then do
    let (m,frame) <- readGraphUnit path source path
    if frame.isSome then throw "physical modules cannot be isolated"
    pure m
  else parseModule path source

@[noinline] private def admitInput (graph : ModuleGraph) : IO (Except String Frontend) :=
  pure (Frontend.admit graph)

private def timedParse (costs : IO.Ref Costs) (path source : String) (graph : Bool) : IO ParsedModule := do
  let start <- IO.monoNanosNow
  let parsed <- parseInput path source graph
  let stop <- IO.monoNanosNow
  costs.modify fun c => {c with parses := c.parses + 1, parsedBytes := c.parsedBytes + source.utf8ByteSize,
                                parseNs := c.parseNs + (stop - start)}
  IO.ofExcept parsed

private def check (s : Capture) (text : String) (m : ParsedModule) : IO Json := do
  unless m.imports.isEmpty do throw <| IO.userError "imports cannot be isolated"
  let graph := ModuleGraph.single s.path text m
  let start <- IO.monoNanosNow
  let result <- admitInput graph
  let stop <- IO.monoNanosNow
  s.costs.modify fun c => {c with checks := c.checks + 1, checkedDecls := c.checkedDecls + m.declarations.size,
                                  checkNs := c.checkNs + (stop - start)}
  match result with
  | .ok _ => return .null
  | .error message =>
    let some d := Driver.diagnostic? message | throw <| IO.userError message
    return d

private def selectDecls (m : ParsedModule) (names : Array String) : IO ParsedModule := do
  unless names.size == 1 || names.size == 2 do throw <| IO.userError "select one target and at most one leaf"
  let mut found := 0
  let mut decls := #[]
  for d in m.declarations do
    match d.value with
    | .domain .. => decls := decls.push d
    | .function _ =>
      if names.contains d.name.text then
        found := found + 1
        decls := decls.push d
    | _ => throw <| IO.userError "not a scalar declaration"
  unless found == names.size do throw <| IO.userError "unknown or repeated function selection"
  return {m with declarations := decls}

private def handle (state : IO.Ref (Option Capture)) (serial : IO.Ref Nat) (req : Json) : IO Json := do
  let op <- Driver.stringField req "op"
  if op == "begin" then
    if (<- state.get).isSome then throw <| IO.userError "capture already active"
    let path <- Driver.stringField req "path"
    let source <- Driver.stringField req "source"
    let reuse <- IO.ofExcept <| req.getObjValAs? Bool "reuse"
    let costs <- IO.mkRef ({} : Costs)
    -- The control performs the old preliminary imports parse and syntax
    -- parse, then reparses every checked overlay as a graph unit.
    if !reuse then discard <| timedParse costs path source false
    let parsed <- timedParse costs path source false
    let id := (<- serial.get) + 1
    serial.set id
    state.set <| some {id,path,source,costs,retained := if reuse then some parsed else none}
    return Json.mkObj [("capture",toJson id),("tree",SyntaxJson.tree parsed)]
  let some s <- state.get | throw <| IO.userError "no active capture"
  unless (<- IO.ofExcept <| req.getObjValAs? Nat "capture") == s.id do throw <| IO.userError "invalid capture"
  if op == "end" then
    state.set none
    return toJson (<- s.costs.get)
  match s.retained,op with
  | some parsed,"whole" => check s s.source parsed
  | some parsed,"select" =>
    let names <- IO.ofExcept <| req.getObjValAs? (Array String) "names"
    check s s.source (<- selectDecls parsed names)
  | none,"overlay" =>
    let text <- Driver.stringField req "source"
    let label := (_root_.System.FilePath.mk s.path).fileName.getD s.path
    check s text (<- timedParse s.costs label text true)
  | _,_ => throw <| IO.userError "operation not supported by this arm"

end DiagnosticStudy

def main : IO Unit := do
  let input <- IO.getStdin
  let out <- IO.getStdout
  let state <- IO.mkRef none
  let serial <- IO.mkRef 0
  out.putStrLn "{\"ready\":1}"
  out.flush
  repeat
    let line <- input.getLine
    if line.isEmpty then break
    let response <- try
      let value <- DiagnosticStudy.handle state serial (<- IO.ofExcept <| Json.parse line)
      pure <| Json.mkObj [("result",value)]
    catch e => pure <| Json.mkObj [("error",(Driver.failure e).2)]
    out.putStrLn response.compress
    out.flush
