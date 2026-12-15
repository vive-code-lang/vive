-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import Vive.Compiler.Coverage.Rendered
import Vive.Compiler.Rendered.Views
import Vive.Compiler.Rendered.ObjectExports
import Vive.Compiler.Rendered.ObjectArguments
import Vive.Compiler.RenderedFloating.Export
import Vive.Compiler.ValueABI.Rendered
import Vive.C.RuntimeHeader
import ViveProofs.Exports
import ViveProofs.Renderer.Hosted
import ViveProofs.Renderer.Ordered.Runtime

/-! Replay a public result from a retained source, including refusal
    at input validation and refusal inside the worker. -/
open Vive.Compiler.Rendered in
run_cmd
  let r : Request := {symbol := "vive_entry"}
  for body in ["n:word):word\n  guard i < n\n  i += 1\n  return n",
      "n:word):word\n  i += 1\n  return i +% (n *% 0)",
      "src:bytes)\n  guard i < src.len\n  i += 1",
      "edit dst:mutview<i16>, src:i16[])\n  dst[i] = src[i]\n  i += 1"] do
    let program (mode : String) := "pub fn step(" ++ mode ++ " i:word, " ++ body
    let input ← IO.ofExcept (Vive.Compiler.fromSource (program "edit"))
    let g ← IO.ofExcept (Objects.specialize r input "step")
    let worker ← IO.ofExcept (r.prepare g "step")
    let raw ← IO.ofExcept (r.emit input "step")
    let copy ← IO.ofExcept (r.emit (← IO.ofExcept (Vive.Compiler.fromSource (program "val"))) "step")
    -- Give the real edit worker the address of a private copy.
    let definition := copy.unit.definitions.getLast!.replace "(x0," "(&x0,"
    let definitions := raw.unit.definitions.dropLast ++ [definition]
    let changed : Vive.Core.Result Vive.C.Export := .ok {raw with unit := {raw.unit with definitions}}
    -- Simulate a candidate that drops the edit binding during optimization.
    let model := worker.lowering.graph
    let target := {model with procs := model.procs.map fun proc =>
      {proc with decl := {proc.decl with args := proc.decl.args.map fun slot => {slot with binding := none}}}}
    let graph := Thunk.pure (.ok target : Vive.Core.Result _)
    if (readArtifact g "step" changed graph).isOk ||
        (Vive.Compiler.RenderedFloating.Export.read g "step" changed graph).isOk ||
        (Vive.Compiler.ValueABI.Rendered.verify (.framed 2 1) g worker.lowering.graph "step" false changed).isOk ||
        (Views.emission r g "step" changed).isOk ||
        (ObjectExports.readArtifact g worker.lowering "step" r.symbol changed).isOk ||
        (ObjectArguments.readArtifact g worker.lowering "step" r.symbol changed).isOk then
      throwError "accepted a private copy of an edited cursor"
  let input ← IO.ofExcept (Vive.Compiler.fromSource
    "fn work(val a b:i8):i8
  a += 1
  return b
pub fn step(n:i8):i8 => work(n, n)?")
  let g ← IO.ofExcept (Objects.specialize r input "step")
  let product ← IO.ofExcept (r.emit input "step")
  let read := fun p => Vive.Compiler.RenderedFloating.Export.read g "step" (.ok p) (r.candidate g "step").graph
  let worker ← IO.ofExcept (r.prepare g "step")
  let objects := fun p => ObjectExports.readArtifact g worker.lowering "step" r.symbol (.ok p)
  discard <| IO.ofExcept (objects product)
  discard <| IO.ofExcept (read product)
  let copy := "vv_arg_address(VV_LITERAL(int8_t){ (*a0) })"
  for changed in ["&(*a0)", copy.replace "int8_t" "uint8_t"] do
    let definitions := product.unit.definitions.map (·.replace copy changed)
    let altered : Vive.C.Export := {product with unit := {product.unit with definitions}}
    if (read altered).isOk || (objects altered).isOk then
      throwError "accepted changed scalar copies at {changed}"
  let cast (width : String) := Vive.Compiler.fromSource
    ("type Limit = range<0,42,u64>\nfn cast<T:integer>(n:word):word => T(n)?.bits\n" ++
     "pub fn step(n:word):word => cast<" ++ width ++ ">(n)?")
  let full ← IO.ofExcept (r.emit (← IO.ofExcept (cast "u64")) "step")
  for ty in ["u64","Limit"] do
    let g ← IO.ofExcept (Objects.specialize r (← IO.ofExcept (cast ty)) "step")
    let accepted := (readArtifact g "step" (.ok full) (r.candidate g "step").graph).isOk
    unless accepted == (ty == "u64") do throwError "incorrect refusal edge for conversion to {ty}"

open ViveProofs
run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/integers/kernels.vive"
  let t ← IO.ofExcept (Surface.certify files "update")
  let c ← IO.ofExcept (Exports.certify t.selected {symbol := "vive_update"})
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .int (some 999) true)
  for (x, y, status, result) in [(-41,0,false,999), (-40,100,true,60), (99,2,false,999)] do
    let .returned ok store := c.run [x,y] 3 caller 100 | throwError "expected return"
    unless ok == status && (store 3).bind (·.contents) == some result && store 2 == caller 2 do
      throwError "incorrect public result for {x}, {y}"
  for (before, after_) in [("&x0, &x1","&x1, &x0"), ("*result = x2","*result = x1"),
                           ("UINT64_C(100)","UINT64_C(99)")] do
    let changed := c.call.text.replace before after_
    unless changed != c.call.text do throwError "edit missed wrapper"
    let product := {c.product with unit := {c.product.unit with
      definitions := c.product.unit.definitions.dropLast ++ [changed]}}
    if (Vive.Core.Native.ScalarC.inspectExport t.selected.graph "update" product).isOk then
      throwError "accepted {after_}"

run_cmd
  let files ← Vive.Source.load "../../core/std/bfloat16.vive"
  let selected ← IO.ofExcept (Surface.certify files "narrow")
  let c ← IO.ofExcept (Exports.certify selected.selected {symbol := "vive_narrow"})
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 none true)
  -- Halfway values rounding down and up, and a signaling NaN with high padding.
  for (bits,value) in [(0x3f808000,0x3f80),(0x3f818000,0x3f82),(0xffffffff7f800001,0x7fc0)] do
    let .returned true store := c.run [bits] 0 caller 50 | throwError "missing BF16 result"
    unless Exports.hostResult 0 true store == some value do throwError "incorrect BF16 result for {bits}"

run_cmd
  let file := "../../surface/spec/examples/checked-division.vive"
  let files ← Vive.Source.load file
  for name in ["quotient", "remainder"] do
    let t ← IO.ofExcept (Surface.certify files name)
    let c ← IO.ofExcept (Exports.certify t.selected {symbol := "vive_" ++ name})
    for (x,y) in ([(19,4),(19,0),(0xffffffffffffffff,1)] : List (UInt64 × UInt64)) do
      let goal := if y == 0 then none else some (if name == "quotient" then x / y else x % y)
      let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 999) true)
      let .returned ok output := c.run [Int.ofNat x.toNat,Int.ofNat y.toNat] 0 caller 50
        | throwError "expected {name} to return"
      unless ok == goal.isSome && Exports.hostResult 0 ok output == goal do
        throwError "incorrect {name} result for {x}, {y}"

run_cmd
  for (body,expected) in [("return 18446744073709551615", Exports.Executable.Outcome.exited 0 "18446744073709551615\n"),
                          ("n := word(18446744073709551615)\n  return n + 1", .exited 1 "")] do
    let text := "pub fn main():word\n  " ++ body
    let input ← IO.ofExcept (Vive.Compiler.fromSource text)
    let (graph,_) ← IO.ofExcept (input.prepareRoots "main")
    let e ← IO.ofExcept (Exports.Executable.read input graph)
    unless e.execute 50 == expected do throwError "incorrect main observation for {body}"

run_cmd
  let source ← IO.FS.readFile "../../surface/spec/examples/checked-division.vive"
  let text := source ++ "\npub fn divide(x y:word):word => quotient(x,y)?"
  let files ← IO.ofExcept ({texts := [("<source>",text)]} : Vive.Source.Files).bindFrameImports
  let t ← IO.ofExcept (Surface.certify files "divide")
  let c ← IO.ofExcept (Exports.certify t.selected {symbol := "vive_divide"})
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
  for (den,status,answer) in [(4,true,5),(0,false,99)] do
    let .returned flag out := c.run [23,den] 0 caller 30 | throwError "missing nested division return"
    unless flag == status && (out 0).bind (·.contents) == some answer do throwError "incorrect nested division"

  let input ← Vive.Compiler.load "../../core/spec/examples/literal-divmod.vive"
  let (graph,_) ← IO.ofExcept (input.prepareRoots "main")
  let e ← IO.ofExcept (Exports.Executable.read input graph)
  unless e.execute 30 == .exited 0 "31\n" do throwError "incorrect main result after the table call"

open Vive.Core.Native.ScalarC.Hosted Vive.C.Scalar.Foreign in
run_cmd
  let path ← IO.FS.realPath "../../core/bench/scalar-inputs/foreign.vive"
  let p ← Vive.Compiler.load path
  let req : Vive.Compiler.Rendered.Request := {symbol := "vive_entry", options := {trusted := [path.toString]}}
  let product ← IO.ofExcept (req.emit p "foreign_inputs")
  let texts := product.unit.definitions
  let some h := texts.findSome? Parser.read | throwError "missing foreign adapter"
  let a ← IO.ofExcept (inspect (catalog p) p texts "probe" h.name)
  let (graph,_) ← IO.ofExcept (p.prepareRoots "probe")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "probe" "" false)
  let .object fields := Vive.Compiler.Coverage.renderedWorker graph l "probe"
    (.mk fun _ => Vive.Compiler.Rendered.Emitted.read l) (Vive.Core.Typing.certify graph "probe")
    | throwError "missing external worker report"
  let some (.array [.string sym]) := fields.lookup "providerSymbols" | throwError "unverified direct provider"
  unless sym == h.symbol do throwError "direct and nested calls select different providers"
  unless decide (Prototype product.unit.declarations a.handler) do throwError "incorrect provider prototype"
  let store := fun i => some (Vive.C.Scalar.Cell.mk .u64 [3,7,43,91][i]? true)
  let host := fun symbol args => if symbol == "vive_probe_words" && args == #[some 3,some 7,some 43,none]
    then Reply.mk true #[none,none,none,some 17] else ⟨false,#[]⟩
  let some (true,out) := invoke texts h.name store host | throwError "incorrect external request"
  unless (out 3).bind (·.contents) == some 17 do throwError "missing published stage"
  let some (false,old) := invoke texts h.name store (fun _ _ => ⟨false,#[]⟩) | throwError "refusal read a vacant stage"
  unless old 3 == store 3 do throwError "changed output on provider refusal"
  if (invoke texts h.name store fun _ _ => ⟨true,#[]⟩).isSome then throwError "read an unwritten promised result"

open Vive.C.Scalar.Foreign in
run_cmd
  let p ← Vive.Compiler.load "../../core/bench/foreign/writebacks.vive"
  let name := "ordinary_outputs"
  let (graph,_) ← IO.ofExcept (p.prepareRoots name)
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph name "" false)
  let checked ← IO.ofExcept (Vive.Compiler.Rendered.Hosted.verify graph l name)
  let texts := checked.unit.definitions
  let init := checked.checked.chain.image.root.worker.storage [7]
  let first := Vive.C.Scalar.Shared.start (Vive.C.Scalar.Worker.resolve texts) (l.toModule.symbol name) init
  for sample in [true,false] do
    for choose in [true,false] do
      let provider : Service (List (String × Words)) := fun sym args seen =>
        let reply : Reply := if sym == "vf_sample" then
            if sample then ⟨true,#[none,none,some 13]⟩ else ⟨false,#[]⟩
          else if choose then ⟨true,#[none,some 17,none,none,some 42]⟩
          else ⟨false,#[none,none,none,some 23,some 42]⟩
        (reply,seen ++ [(sym,args)])
      let (.returned true out,log) := Vive.C.Scalar.Shared.External.run texts provider 50 (first,[]) | throwError "missing external call result"
      let kept := if sample then 13 else 91
      unless log == [("vf_sample",#[some 7,some 7,none]),("vf_choose",#[some 7,none,some kept,none,none,none])] do
        throwError "incorrect host request history"
      let result := if choose then 17 else 23
      unless (out 1).bind (·.contents) == some result && (out 2).bind (·.contents) == some 42 do
        throwError "lost a promised stage"

open Vive.C.Scalar.Foreign in
run_cmd
  let path ← IO.FS.realPath "../../core/bench/scalar-inputs/foreign.vive"
  let files ← Vive.Source.load path
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 999) true)
  for name in ["foreign_inputs","forwarded_inputs"] do
    let selected := (← IO.ofExcept (Surface.certify files name)).selected
    let req : Exports.Request := {symbol := "vive_" ++ name, options := {trusted := [path.toString]}}
    let c ← IO.ofExcept (Exports.Hosted.certify selected req)
    for accept in [true,false] do
      let service : Service (List (String × Words)) := fun sym args trace =>
        (⟨accept,#[none,none,none,some 17]⟩,(sym,args) :: trace)
      let (.returned ok out,trace) := Exports.Hosted.run c service [5] 0 caller 50 []
        | throwError "missing public provider return"
      let (status,result) := if name == "foreign_inputs" then (true, if accept then 22 else 5)
                             else (accept, if accept then 17 else 999)
      unless trace == [("vive_probe_words",#[some 5,some 5,some 43,none])] && ok == status &&
          (out 0).bind (·.contents) == some result && out 1 == caller 1 do
        throwError "incorrect public provider call"
    let unit := {c.product.unit with declarations := c.product.unit.declarations.map (·.replace "extern bool vive_probe_words(" "extern bool other(")}
    if (Vive.Compiler.Rendered.Hosted.readArtifact selected.graph name (.ok {c.product with unit})
        (Thunk.pure (.ok c.target))).isOk then throwError "unresolved provider declaration"

-- Both nested loop bounds use the original sequence of comparisons.
private def nested := "pub proc accumulate in limit:word result?:word ok = result err =
  locals index:word lap:word
  set result 1
  set lap 0
outer:
  lt lap 3 else done
  set index 0
inner:
  lt index limit else advance
  xor result result index
  mul result result 29
  add index index 1
  jump inner
advance:
  add lap lap 1
  jump outer
done: return ok
end"

run_cmd
  let files : Vive.Source.Files := {texts := [("nested.vive",nested)]}
  let t ← IO.ofExcept (Surface.certify files "accumulate")
  let req : Exports.Request := {symbol := "vive_accumulate"}
  let issued := req.emit t.input "accumulate"
  let c ← IO.ofExcept (Exports.Motion.certify t.selected req)
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 none true)
  let macros := fun _ : String => false
  for n in [0,1,2,3,11] do
    let fold := fun (v : UInt64) => (List.range n).foldl (fun x i => (x ^^^ i.toUInt64) * 29) v
    let expected := fold (fold (fold 1))
    let .returned true out := Exports.Motion.call c macros [n] 0 caller 500
      | throwError "missing nested loop result"
    unless Exports.hostResult 0 true out == some expected do throwError "incorrect nested loop result"
  let raw ← IO.ofExcept issued
  let wrong := raw.unit.definitions.map (·.replace "< UINT64_C(2) :" "< UINT64_C(1) :")
  let edited := {raw with unit := {raw.unit with definitions := wrong}}
  if (Vive.Compiler.Rendered.Motion.readArtifact t.selected.graph "accumulate" (.ok edited)
      (Thunk.pure (.ok c.cold.target))).isOk then throwError "validated a missing second iteration"

-- An ordinary worker body can contain many labels at the same directive depth.
run_cmd
  let body := "\n".intercalate (List.replicate 131072 "  x++;")
  let code := "#if " ++ Vive.C.Preprocessor.Speed.condition ++ "\n" ++ body ++ "\n#else\n  y++;\n#endif"
  unless Vive.C.Preprocessor.Projection.select true code == some body do
    throwError "changed a long worker body"

private def hoist := "pub proc mix in seed:word limit:word result?:word ok = result err =
  locals lap:word i:word index:word scaled:word base:word high:word mask:word sample:word
  xor base seed 131072
  set result 1
  set i 0
  set index seed
loop:
  lt i limit else done
  shr high base 17
  xor mask high seed
  shl scaled index 3
  xor sample mask scaled
  xor result result sample
  mul result result 29
  add index index 5
  add i i 1
  jump loop
done:
  set lap 0
outer:
  lt lap 3 else finish
  set i 0
inner:
  lt i limit else next
  xor result result i
  mul result result 29
  add i i 1
  jump inner
next:
  add lap lap 1
  jump outer
finish:
  return ok
end"

run_cmd
  let files : Vive.Source.Files := {texts := [("motion.vive",hoist)]}
  let t ← IO.ofExcept (Surface.certify files "mix")
  let req : Exports.Request := {symbol := "vive_mix"}
  let c ← IO.ofExcept (Exports.Motion.certify t.selected req)
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 none true)
  let seed := UInt64.ofNat (2^64-4)
  let mask := ((seed ^^^ 131072) >>> 17) ^^^ seed
  for (optimized,size) in [(false,false),(true,false),(true,true),(false,true)] do
    let macros := fun key => (optimized && key == "__OPTIMIZE__") || (size && key == "__OPTIMIZE_SIZE__")
    for n in [0,1,8] do
      let first := (List.range n).foldl (fun total i => (total ^^^ mask ^^^ ((seed + i.toUInt64*5) * 8)) * 29) 1
      let fold := fun (v : UInt64) => (List.range n).foldl (fun x i => (x ^^^ i.toUInt64) * 29) v
      let expected := fold (fold (fold first))
      let .returned true out := Exports.Motion.call c macros [seed.toNat,n] 0 caller 500
        | throwError "missing motion result"
      unless Exports.hostResult 0 true out == some expected do throwError "incorrect hoisted word"
  let raw ← IO.ofExcept (req.emit t.input "mix")
  let changed := fun condition =>
    let directive := "#if defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)\n"
    let definitions := raw.unit.definitions.map (·.replace directive ("#if " ++ condition ++ "\n"))
    Vive.Compiler.Rendered.Motion.readArtifact t.selected.graph "mix"
      (.ok {raw with unit := {raw.unit with definitions}}) (Thunk.pure (.ok c.cold.target))
  let _ ← IO.ofExcept (changed "!(!defined(__OPTIMIZE__) || defined(__OPTIMIZE_SIZE__))")
  if (changed "defined(__OPTIMIZE__)").isOk then throwError "ignored the size macro"
  for (before,after_) in [("goto L4_motion_init;","goto L4_motion_lap_5;"),("+= UINT64_C(40);","+= UINT64_C(39);")] do
    let definitions := raw.unit.definitions.map (·.replace before after_)
    let edited := {raw with unit := {raw.unit with definitions}}
    if (Vive.Compiler.Rendered.Motion.readArtifact t.selected.graph "mix" (.ok edited)
        (Thunk.pure (.ok c.cold.target))).isOk then throwError "validated an incorrect motion recurrence"

-- The runtime count rejects an ascent that wraps before its ordinary test can fail.
private def stride := "extern c proc pulse = vv_pulse in value:word ok = err =
extern c proc get = vv_get in x:word target?:word ok = target err =
pub proc mix in seed:word limit:word result?:word ok = result err =
  locals i:word sample:word
  call get seed i else refused
loop:
  lt i limit else done
  mul sample i 7
  call pulse sample else refused
  add i i 8
  jump loop
done: set result i
  return ok
refused: return err
end"

open Vive.C.Scalar.Foreign in
run_cmd
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  unless (Vive.C.Scalar.Ordered.Runtime.inspect? header).isSome do throwError "unresolved trip helper"
  let files : Vive.Source.Files := {texts := [("stride.vive",stride)]}
  let t ← IO.ofExcept (Surface.certify files "mix")
  let req : Exports.Request := {symbol := "vive_mix", options := {trusted := ["stride.vive"]}}
  let c ← IO.ofExcept (Exports.Motion.certifyHosted t.selected req)
  let issued := req.emit t.input "mix"
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
  let maxWord : UInt64 := 18446744073709551615
  for (start,limit,expected,events) in [(maxWord-1,maxWord,none,[maxWord-1,6,14,22]),
      (0,17,some 24,[0,8,16]),(1,1,some 1,[])] do
    let host : Service (List Words) := fun sym args xs =>
      if sym == "vv_get" then (⟨true,#[none,(args[0]?).join.map (·+1)]⟩,xs)
      else (⟨xs.length < 3,#[]⟩,args :: xs)
    for fast in [false,true] do
      let macros := fun key => fast && key == "__OPTIMIZE__"
      let (.returned ok out,calls) := Exports.Target.serviceCall macros issued host [(start-1).toNat,limit.toNat] 0 caller 100 []
        | throwError "missing counted-loop return"
      unless calls.reverse == events.map (fun v => #[some (v*7)]) && ok == expected.isSome &&
          (out 0).bind (·.contents) == some (expected.getD 99) do throwError "incorrect counted-loop trace"
  let raw ← IO.ofExcept issued
  for (before,after_) in [("VV_LOOP_LT","VV_LOOP_LE"),("++lap","lap += 2"),("+= UINT64_C(56)","+= UINT64_C(8)")] do
    let definitions := raw.unit.definitions.map (·.replace before after_)
    let edit := {raw with unit := {raw.unit with definitions}}
    if (Vive.Compiler.Rendered.Motion.readArtifact t.selected.graph "mix" (.ok edit)
        (Thunk.pure (.ok c.cold.target))).isOk then throwError "accepted an incorrect counted loop"

private def retained := "extern c proc pulse = vv_pulse in value:word ok = err =
pub proc retain in x:word result?:word ok = result err =
  locals mode:word
  set mode 11
  call pulse mode else refused
  add result x mode
  return ok
refused:
  return err
end"

run_cmd
  let files : Vive.Source.Files := {texts := [("retain.vive",retained)]}
  let t ← IO.ofExcept (Surface.certify files "retain")
  let req : Exports.Request := {symbol := "vive_retain", options := {trusted := ["retain.vive"]}}
  let c ← IO.ofExcept (Exports.Hosted.certify t.selected req)
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
  for accept in [true,false] do
    let host : Vive.C.Scalar.Foreign.Service Bool := fun sym xs _ =>
      (⟨accept,#[]⟩,sym == "vv_pulse" && xs == #[some 11])
    let (.returned flag out,true) := Exports.Hosted.run c host [18446744073709551615] 0 caller 20 false
      | throwError "wrong by-value argument"
    unless flag == accept && (out 0).bind (·.contents) == some (if accept then 10 else 99) do
      throwError "lost a retained word"
