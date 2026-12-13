-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Correspondence.Sources.Packages
import Vive.Compiler.Package.Link
import Vive.Compiler.Package.Load
import ViveProofs.ABI
import ViveProofs.Exports.Axis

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
  let files ← Vive.Source.load (dir ++ "/source.vive")
  for name in entries do
    for byValue in [false,true] do
      if name == "result_echo" || name == "combine" then
        let symbol := "vive_" ++ name
        let req : Vive.Compiler.Rendered.Request := {symbol,options := {valueRoots := if byValue then [symbol] else []}}
        discard <| IO.ofExcept (Document.certifyFiles files name req)
      let source ← IO.ofExcept (Routes.origin p {name,byValue})
      for mode in [Vive.Surface.CallPlan.Mode.inline, .shared] do
        let route ← IO.ofExcept (Routes.certify source mode)
        discard <| IO.ofExcept (route.results.mapError (·.explain))
        if mode == .inline && !byValue && name == "named_echo" then corruptReturns route.result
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

/-- The invalid tag is produced on the second iteration. Confirm
that the changed worker really returns it, then ask for the proof. -/
private def loopCarried : IO Unit := do
  let files ← Vive.Source.load "../../surface/tests/numeric/signed/copyable-counts/source.vive"
  for name in ["named","record_boundary"] do
    let src ← IO.ofExcept (Inputs.certify files {name,symbol := "vive_result"})
    discard <| IO.ofExcept (src.results.mapError (·.explain))
    if name == "named" then
      let c := src.certificate
      let code := c.proc.code.map fun ins => match ins with
        | .step (.set dst (.lit v)) yes no => if v == 2 then .step (.set dst (.lit 3)) yes no else ins
        | _ => ins
      let bad := c.proc.withCode code
      let args := c.layout.args (Vive.Compiler.ValueABI.words [2,0])
      let result := Vive.Core.Reference.Machine.exec c.graph {} (3*code.size) (Vive.Core.Reference.Machine.frame bad args) [] {}
      let .ok (.returned true slots,_) := result | throw (IO.userError "expected a completed two-iteration loop")
      let some (.word 3) := slots[c.layout.inputs.width]?.join | throw (IO.userError "missing changed loop tag")
      let pre ← IO.ofExcept ((Vive.Compiler.ValueABI.preflight c.layout bad).mapError (·.explain))
      if (Vive.Compiler.ValueABI.Results.postflight c.graph pre).isOk then
        throw (IO.userError "accepted a malformed loop-carried variant")

private def orderedDifference : IO Unit := do
  let text := "module bounds; pub diff(x y:u8) -> u8 { if x <= y { return 0; } return x - y; }"
  let front ← IO.ofExcept (Vive.Compiler.Correspondence.Lexical.resolveText text)
  let body ← IO.ofExcept (Routes.origin {toFrontend := front} {name := "diff"})
  let src ← IO.ofExcept (Routes.certify body .inline)
  discard <| IO.ofExcept (src.results.mapError (·.explain))
  let c := src.result
  let reversed := c.proc.code.map fun ins => match ins with
    | .step (.bin .sub dst x y) ok err => .step (.bin .sub dst y x) ok err
    | _ => ins
  let pre ← IO.ofExcept ((Vive.Compiler.ValueABI.preflight c.layout (c.proc.withCode reversed)).mapError (·.explain))
  if (Vive.Compiler.ValueABI.Results.postflight c.graph pre).isOk then
    throw (IO.userError "accepted y - x on the x > y branch")

private def packageChecks : IO Unit := do
  let identity := "packets@1"
  let request : Vive.Compiler.Package.SourceRequest := {
    identity, directory := dir, sources := [],
    logicalModules := some [{name := unitName, surface := some ["source.vive"]}]}
  let p ← Vive.Compiler.Package.admitSources request [] [] (some {})
  let graph ← IO.ofExcept (Vive.Compiler.Package.link [p.product.image])
  let some index := p.sources.index? | throw (IO.userError "missing retained package syntax")
  let some m := p.sources.scope.modules[identity ++ "/" ++ unitName]? | throw (IO.userError "missing module")
  let hints := Vive.Compiler.ValueABI.Results.fromCatalog (Vive.Compiler.Correspondence.packageCatalog [p] graph)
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
    discard <| IO.ofExcept ((call.results hints).mapError (·.explain))
    if logical == "named_echo" || logical == "combine" then
      discard <| IO.ofExcept (result.attach graph)
    let text := result.code.code
    let accepts := fun candidate =>
      (Tuple.inspect candidate symbol false input.schema.shape.width result.output.width
        (recipe.entryRanges.map Packages.GuardC.rejects)).isOk
    for r in recipe.entryRanges do
      if accepts (text.replace (r.invalidInput fun i => s!"x{i}") "false") then
        throw (IO.userError s!"{logical}: accepted a disabled word guard")
    for line in text.splitOn "\n" do
      if (line.splitOn "vv_byte_range").length > 1 && accepts (text.replace line "") then
        throw (IO.userError s!"{logical}: accepted a missing destination test")
    if let first :: second :: _ := result.image.adapter.outputs then
      if accepts (text.replace ("*" ++ second ++ " =") ("*" ++ first ++ " =")) then
        throw (IO.userError s!"{logical}: accepted an overwritten destination")

run_cmd
  direct
  loopCarried
  orderedDifference
  packageChecks
  IO.println s!"Checked direct and packaged C value adapters for {entries.length} logical declarations."


private def pair := "proc pair in seed:word limit:word first?:word second?:word ok = first second err =
  locals i:word total:word sample:word
  set i seed
  set total 1
loop:
  lt i limit else done
  mul sample i 7
  eq sample 42 -> refused again
again:
  xor total total sample
  add i i 8
  jump loop
done:
  set first i
  set second total
  return ok
refused: return err
end"

run_cmd
  let files : Vive.Source.Files := {texts := [("pair.vive",pair)]}
  let t ← IO.ofExcept (ViveProofs.Surface.certify files "pair")
  for style in [false,true] do
    let req : ViveProofs.Exports.Request := {symbol := "vive_pair",options := {valueRoots := if style then ["vive_pair"] else []}}
    let c ← IO.ofExcept (Vive.Compiler.ValueABI.Rendered.readBoth (.framed 2 2) t.input t.selected.graph "pair" req)
    let dst : Vive.C.Scalar.Destinations := fun i => 16 + i.toUInt64 * 8
    let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
    let maxWord : UInt64 := 18446744073709551615
    for fast in [true,false] do
      let macros := fun key => fast && key == "__OPTIMIZE__"
      for (seed,limit,expected) in [(maxWord-1,maxWord,none),(0,17,some [24,73]),(6,6,some [6,1])] do
        let args := Vive.Compiler.ValueABI.words [seed,limit]
        let .returned ok fields store := Tuple.Profiles.call c macros args dst caller 100 | throwError "missing tuple return"
        let stored := [0,1].map fun i => (store (dst i).toNat).bind (·.contents)
        let result := if style then some (expected.getD [0,0]) else none
        let writes := if style then [99,99] else expected.getD [99,99]
        unless ok == expected.isSome && fields == result && stored == writes.map some do
          throwError "incorrect publication in a profiled tuple"


run_cmd do
  let files ← Vive.Source.load "../../core/std/strided_range.vive"
  let symbol := "vive_rows"
  for valueRoots in [[],[symbol]] do
    discard <| IO.ofExcept (ViveProofs.Exports.Axis.certify files "byte_rows_envelope"
      {symbol, options := {valueRoots}})

  -- Replay the signed endpoint checks and the count through the emitted pointer wrapper.
  let name := "affine_slot_count"
  let source ← IO.ofExcept (ViveProofs.Surface.certify files name)
  let code ← IO.ofExcept (Vive.Compiler.ValueABI.Rendered.readBoth (.framed 4 1)
    source.input source.selected.graph name {symbol := "vive_slots"})
  let hi : UInt64 := -1
  let cases_ : List (UInt64 × UInt64 × UInt64 × UInt64) := [
    (hi,0,hi,0), (0,1,0,0), (1,7,3,7), (19,7,-3,7), (hi,hi,0,1),
    (0,hi,1,1), (0,4,hi/3,1), (hi,2,0x8000000000000000,4), (0,3,-1,1), (hi,2,1,4), (0,hi,3,1)]
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
  for (origin,count,stride,width) in cases_ do
    let a := ViveProofs.Arithmetic.Axis.ofWords 1 count stride
    let first := origin.toNat - a.first
    let last := first + a.travel
    let valid := count == 0 || (width != 0 && a.first ≤ origin.toNat && last < 2^64)
    let result := ViveProofs.Arithmetic.Axis.slotCount count.toNat (first/width.toNat) (last/width.toNat)
    let args := Vive.Compiler.ValueABI.words [origin,count,stride,width]
    let .returned ok _ store := Tuple.Profiles.call code (fun _ => false) args (fun _ => 16) caller 100
      | throwError "missing slot count"
    unless ok == valid && (store 16).bind (·.contents) == some (if valid then result else 99) do
      throwError "incorrect count or refusal at {origin}, {count}, {stride}, {width}"

-- Narrow arithmetic and a converted branch can occur in the same tuple worker.
run_cmd
  let text := "fn pair(a b:word) -> sum flag:word
  low = (a +% b) & 0xffffffff
  valid = if 0 < b && b <= 1024 then 1 else 0
  return low, valid"
  let p ← IO.ofExcept (Vive.Compiler.fromSource text)
  let req : ViveProofs.Exports.Request := {symbol := "vive_pair"}
  discard <| IO.ofExcept (Vive.Compiler.ValueABI.Rendered.readExport (.framed 2 2) p p "pair" req)

private def supplied := "private foreign trusted nounwind proc obtain c vv_obtain in x:word a?:word b?:word ok = a b err =
proc pair in x:word a?:word b?:word ok = a b err =
  call obtain x a b ?
  return ok
end
proc check_pair in x:word ok = err =
  locals a:word b:word
  call pair x a b ?
  return ok
end"

open Vive.C.Scalar.Foreign in
run_cmd
  let files : Vive.Source.Files := {texts := [("supplied.vive",supplied)]}
  for (root,width) in [("pair",2),("check_pair",0)] do
    let t ← IO.ofExcept (ViveProofs.Surface.certify files root)
    let r : Vive.Compiler.Rendered.Request := {symbol := "vive_pair"}
    let candidate ← IO.ofExcept (Vive.Compiler.Rendered.Authority.inspect r t.input t.selected.graph root)
    let action := (r.withGrants candidate.names).emit t.input root
    let l := (← IO.ofExcept (r.prepare t.selected.graph root)).lowering
    let _ ← IO.ofExcept (Vive.Compiler.ValueABI.Rendered.Services.profiled t.selected.graph l.graph root 1 width false action)
    let dst : Vive.C.Scalar.Destinations := fun i => 16 + 8*i.toUInt64
    let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 347) true)
    for take in [true,false] do
      let svc : Service (List Words) := fun _ args calls => (⟨take,#[none,some 31,some 40]⟩,args::calls)
      let (.returned ok none out,seen) := Tuple.Services.selected action (fun _ => false) svc [3] dst caller [] 100
        | throwError "expected provider return"
      let values := [0,1].map fun i => (out (dst i).toNat).bind (·.contents)
      unless seen == [#[some 3,none,none]] && ok == take &&
          values == (if take && width > 0 then [some 31,some 40] else [some 347,some 347]) do
        throwError "lost a provider effect or published the wrong tuple"

end ViveChecks.ABI
