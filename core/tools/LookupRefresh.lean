-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import Vive.Surface.Driver.Native
import Vive.Source.ValueContracts

open Lean Vive.Surface

private structure LookupOrigin where
  path : String
  label : String
  moduleName : String
  line : Nat
  column : Nat
  isPublic : Bool
  kind : String
  deriving BEq, ToJson

private structure Dependency where
  caller : String
  label : String
  root : String
  line : Nat
  column : Nat
  target : String
  targetPath : String
  targetLabel : String
  localDecl : Option LookupOrigin
  member : Option LookupOrigin
  deriving BEq, ToJson

private structure Receipt where
  dependency : Dependency
  answer : Json

private def origin (scope : Resolve.Scope) (d : Decl) : LookupOrigin := Id.run do
  let kind := match d.value with
    | .function {body := .framed ..,..} => "framed-projection"
    | .function _ => "function"
    | .projection .. => "projection"
    | _ => if Resolve.isType d.value then "type" else "other"
  return ⟨scope.unit.path,scope.unit.label,scope.unit.parsed.name.text,d.name.line,d.name.column,d.isPublic,kind⟩

private def probe (graph : ModuleGraph) : Except String (Resolve.Names × Resolve.Scope × Token × Dependency) := do
  unless graph.frames.isEmpty && graph.modules.size ≤ 4 &&
      graph.modules.all (fun u => u.source.utf8ByteSize ≤ 4096) do
    throw "expected a small complete graph of plain Surface modules"
  let names := Resolve.Names.collect graph
  let some caller := names.modules[graph.root]? | throw "missing root scope"
  let some run := caller.declarations["run"]? | throw "expected Surface run"
  let .function fn := run.value | throw "expected a function"
  let .statements #[.ret _ (some (.call site #[]))] := fn.body |
    throw "expected a single authored return of a nullary call"
  unless site.text == "p.pick" do throw "expected a p.pick call"
  let some target := caller.imports["p"]? | throw "expected the p import qualifier"
  let some scope := names.modules[target]? | throw "missing target scope"
  let localDecl := caller.declarations["p.pick"]?
  let member := scope.declarations["pick"]?
  unless (localDecl.toList ++ member.toList).all (fun d => d.value matches .function .. | .projection ..) do
    throw "expected a direct function member, not a constructor or resource"
  let dependency : Dependency := ⟨caller.unit.path,caller.unit.label,graph.root,site.line,site.column,
    target,scope.unit.path,scope.unit.label,localDecl.map (origin caller),member.map (origin scope)⟩
  return (names,caller,site,dependency)

private def resolve (names : Resolve.Names) (scope : Resolve.Scope) (t : Token) (dep : Dependency) : Json :=
  match Resolve.functionName names scope t with
  | .ok name => Json.mkObj [("status", "resolved"), ("name", toJson name.text),
      ("origin", toJson (dep.localDecl <|> dep.member))]
  | .error msg => Json.mkObj [("status", if dep.member.isNone then "absent"
      else if dep.localDecl.isNone && dep.member.any (fun d => !d.isPublic) then "private" else "rejected"),
      ("diagnostic", toJson (Driver.diagnostic? msg)), ("origin", toJson (dep.localDecl <|> dep.member))]

private def rejected (e : IO.Error) : Json :=
  match Driver.diagnostic? e.toString with
  | some diagnostic => Json.mkObj [("status", "rejected"), ("diagnostic", diagnostic)]
  | none => Json.mkObj [("status", "error"), ("reason", toJson e.toString)]

/-- Name evidence is never supplied to admission. Execute freshly lowered Core. -/
private def execute (graph : ModuleGraph) : IO Json := do
  let p ← Program.ofGraph graph
  let some fn := p.checked.functions.find? (·.decl.name.text == "run") |
    throw (IO.userError "missing checked run")
  unless fn.params.isEmpty && (p.checked.types.domain fn.result).isSome do
    throw (IO.userError "expected a nullary numeric result")
  let input ← IO.ofExcept <| p.exportInput "run" (some (← IO.currentDir))
  let prod ← IO.ofExcept <| Export.bindWords input #[]
  let checked ← Driver.checkExecutableProduct prod {}
  IO.ofExcept (Driver.runCore checked p.checked.types fn.result)

private def revalidate (names : Resolve.Names) (scope : Resolve.Scope) (site : Token) (dep : Dependency)
    (old : Option Receipt) : Bool × Receipt :=
  match old.filter (fun r => r.dependency == dep) with
  | some cached => (true,cached)
  | none => (false,⟨dep,resolve names scope site dep⟩)

private def inspect (path : System.FilePath) (old : Option Receipt) : IO (Json × Receipt) := do
  let graph ← ModuleGraph.load path
  let (names, scope, site, dep) ← IO.ofExcept (probe graph)
  let (reused,receipt) := revalidate names scope site dep old
  let observation ← try execute graph catch e => pure (rejected e)
  unless ← graph.unchanged do throw (IO.userError "lookup graph changed during the query")
  let row := Json.mkObj [("status", "observed"), ("reused", toJson reused),
    ("dependency", toJson dep), ("lookup", receipt.answer), ("execution", observation)]
  return (row,receipt)

/-- Overlay only a projection actually produced by Surface's mixed loader.
This probes resolver precedence, not admission of a mixed declaration collision. -/
private def localPriority (plain mixed : System.FilePath) : IO Json := do
  let graph ← ModuleGraph.load plain
  let (names,scope,site,dep) ← IO.ofExcept (probe graph)
  let mixedGraph ← ModuleGraph.load mixed
  let (_,_,some frontend) ← IO.ofExcept (Vive.Source.frameGraph mixedGraph) |
    throw (IO.userError "expected a mixed value frontend")
  let projectedScope := frontend.graph.modules[0]!
  let some projected := projectedScope.parsed.declarations.find? (·.name.text == site.text) |
    throw (IO.userError "missing caller-local mixed projection")
  let .function {body := .framed original _,..} := projected.value |
    throw (IO.userError "expected a framed projection")
  let some physicalScope := frontend.graph.modules.find? (·.parsed.name.text == "place") |
    throw (IO.userError "missing physical provider")
  let some frame := mixedGraph.frames["place"]? | throw (IO.userError "missing physical frame")
  let some authored := frame.unit.declarations.find? (·.procedure.any (·.name == original.name)) |
    throw (IO.userError "missing authored physical declaration")
  unless authored.header.number == projected.name.line && authored.header.column == projected.name.column do
    throw (IO.userError "projection location disagrees with the physical declaration")
  let overlay := {scope with declarations := scope.declarations.insert site.text projected}
  let localDep := {dep with localDecl := some (origin {scope with unit := projectedScope} projected)}
  let (_,baseline) := revalidate names scope site dep none
  let (added,shadowed) := revalidate names overlay site localDep (some baseline)
  let (steady,again) := revalidate names overlay site localDep (some shadowed)
  let (removed,restored) := revalidate names scope site dep (some again)
  let coldShadow := (revalidate names overlay site localDep none).2
  unless again.answer == coldShadow.answer && restored.answer == baseline.answer do
    throw (IO.userError "warm priority differs from cold lookup")
  let selected ← IO.ofExcept (shadowed.answer.getObjValAs? String "name")
  return Json.mkObj [("without", baseline.answer), ("restored", restored.answer),
    ("reused", toJson [added,steady,removed]),
    ("with", Json.mkObj [("name", toJson selected), ("kind", "framed-projection"),
      ("scope", toJson projectedScope.parsed.name.text), ("scopePath", toJson projectedScope.path),
      ("providerPath", toJson physicalScope.path), ("line", toJson authored.header.number),
      ("isPublic", toJson projected.isPublic)])]

/-- Process-local, read-only and deliberately outside the Surface driver protocol. -/
def main (args : List String) : IO UInt32 := do
  if let ["priority",plain,mixed] := args then
    IO.println (← localPriority plain mixed).compress
    return 0
  let [filepath,mode] := args | throw (IO.userError "LookupRefresh.lean ENTRY cold|warm")
  unless ["cold","warm"].contains mode do throw (IO.userError "expected cold or warm mode")
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut previous := none
  repeat
    let request ← stdin.getLine
    if request.isEmpty then break
    try
      unless request.trim == "query" do throw (IO.userError "expected query")
      let (answer,next) ← inspect filepath previous
      previous := if mode == "warm" then some next else none
      stdout.putStrLn answer.compress
    catch e =>
      previous := none
      stdout.putStrLn (rejected e).compress
    stdout.flush
  return 0
