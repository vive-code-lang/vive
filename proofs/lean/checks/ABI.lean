-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.ABI

/-! Exercise both call strategies and the package declaration for the
same signed record and tagged outcome. Mutate the real emitted C to
exercise the independent reader's rejection paths. -/
open ViveProofs.ABI
namespace ViveChecks.ABI

private def dir := "../../surface/tests/records/native-outcome-inputs"
private def unitName := "native_compound_inputs"
private def entries := ["result_echo","unused_result","named_echo","unused_named","combine"]

private def corruptReturns (p : Inputs.Prepared env fn graph req) : IO Unit := do
  let q := p.proc
  let base := p.layout.inputs.width
  let cases_ : List (Bool × List UInt64) := [
    (true,[1,(-2),0,1,0,0]), (false,[3,0,0,0,0,0]), (false,[0,0,0,0,1,0]),
    (false,[1,(-1),0,1,0,0]), (false,[1,(-2),0,2,0,0])]
  for (valid,words) in cases_ do
    let mut code := q.code.map fun ins => match ins with
      | .ret true => .jump q.code.size
      | _ => ins
    for (v,i) in words.zipIdx do
      code := code.push (.step (.set (base+i) (.lit v)) (code.size+1) (code.size+1))
    let changed := q.withCode (code.push (.ret true))
    let test ← IO.ofExcept ((Vive.Compiler.ValueABI.preflight p.layout changed).mapError (·.explain))
    if (Vive.Compiler.ValueABI.Results.postflight p.graph test).isOk != valid then
      throw (IO.userError s!"wrong result classification for {words}")

private def direct : IO Unit := do
  let p ← Vive.Surface.Program.load (dir ++ "/source.vive")
  for name in entries do
    for byValue in [false,true] do
      let source ← IO.ofExcept (Routes.origin p {name,byValue})
      for mode in [Vive.Surface.CallPlan.Mode.inline, .shared] do
        let route ← IO.ofExcept (Routes.certify source mode)
        if mode == .inline then
          discard <| IO.ofExcept ((Vive.Compiler.ValueABI.Results.postflight route.result.graph
            route.result.validation.reference).mapError (·.explain))
          if !byValue && name == "named_echo" then corruptReturns route.result
        if mode == .shared || name == "named_echo" || name == "combine" then
          let code ← IO.ofExcept route.result.render
          if let .intermediate _ gap := code then
            throw (IO.userError s!"{name}: missing original worker correspondence: {gap.reason}")
        let image ← IO.ofExcept route.result.adapter
        if byValue then
          if let first :: second :: _ := image.adapter.outputs then
            let text := route.result.callable.wrapper.code
            if (Vive.C.Scalar.Parser.Tuple.parse (text.replace ("." ++ second ++ " =") ("." ++ first ++ " ="))).isSome then
              throw (IO.userError s!"{name}: accepted an overwritten struct field")

private def packageChecks : IO Unit := do
  let identity := "packets@1"
  let request : Vive.Compiler.Package.SourceRequest := {
    identity, directory := dir, sources := [],
    logicalModules := some [{name := unitName, surface := some ["source.vive"]}]}
  let p ← Vive.Compiler.Package.admitSources request [] [] (some {})
  let graph ← IO.ofExcept (Vive.Compiler.Package.link [p.product.image])
  let some index := p.sources.index? | throw (IO.userError "missing retained package syntax")
  let some m := p.sources.scope.modules[identity ++ "/" ++ unitName]? | throw (IO.userError "missing module")
  for logical in entries do
    let name := Vive.Surface.Package.memberName m.package m.name logical
    let symbol := "vive_" ++ logical
    let some contract := p.sources.rules.find? (·.name == name) | throw (IO.userError "missing entry contract")
    let request := {symbol,name,headerInline:=true,entryRanges := Packages.entryRanges contract : Vive.Compiler.Package.Export}
    let plan ← IO.ofExcept (Vive.Compiler.Package.plan graph [request] [])
    let some recipe := plan.units.find? (·.host) | throw (IO.userError "missing host recipe")
    let input ← IO.ofExcept (Packages.host index.types m logical request recipe)
    let result ← IO.ofExcept (Packages.emit input)
    let header ← IO.ofExcept result.atHeader
    let call ← IO.ofExcept (header.attach graph)
    if logical != "result_echo" then discard <| IO.ofExcept (call.results.mapError (·.explain))
    if logical == "named_echo" || logical == "combine" then
      discard <| IO.ofExcept (result.attach graph)
    let text := result.code.code
    let accepts := fun candidate =>
      (Tuple.inspect candidate symbol false input.schema.shape.width result.output.width
        (recipe.entryRanges.map Packages.GuardC.rejects)).isOk
    for r in recipe.entryRanges do
      if accepts (text.replace r.invalidInput "false") then
        throw (IO.userError s!"{logical}: accepted a disabled word guard")
    for line in text.splitOn "\n" do
      if (line.splitOn "vv_byte_range").length > 1 && accepts (text.replace line "") then
        throw (IO.userError s!"{logical}: accepted a missing destination test")
    if let first :: second :: _ := result.image.adapter.outputs then
      if accepts (text.replace ("*" ++ second ++ " =") ("*" ++ first ++ " =")) then
        throw (IO.userError s!"{logical}: accepted an overwritten destination")

run_cmd
  direct
  packageChecks
  IO.println s!"Checked direct and packaged C value adapters for {entries.length} logical declarations."

end ViveChecks.ABI
