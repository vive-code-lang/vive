-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import ViveProofs.Renderer.Floating.Ambient.Half.Profiled
import Lean
import ViveProofs.Exports.Floating.Tuple.Source
import ViveProofs.Exports.Floating.Hosted.Optimized
import ViveProofs.Renderer.Floating.Hosted.File
import ViveProofs.Renderer.Floating.Ambient.MXCSR
import ViveProofs.Renderer.Floating.Ambient.Leaves.Binding

open ViveProofs.Renderer.Floating.Ambient

run_cmd do
  let files ← Vive.Source.load "../../core/tests/integration/ambient_f32/operations.vive"
  let c ← IO.ofExcept (certifyFile files "evaluate")
  IO.println s!"Certified {c.issued.leaves.length} ambient leaves in the selected evaluate worker."
  let operations := ["add","sub","mul","div","eq","ne","lt","le","gt","ge","sqrt","rint","fma",
    "from_i32","from_i64","from_u32","from_u64","trunc_i32","trunc_i64","trunc_u32","trunc_u64"]
  let mut count := 0
  for p in [Vive.IEEE.Precision.binary32, .binary64] do
    let convert := if p = .binary32 then "from_f64" else "from_f32"
    for opcode in convert :: operations do
      let tag := p.spelling ++ "." ++ opcode
      let some op := Vive.Core.AmbientOp.operation? tag | throwError "unknown {tag}"
      let names := (List.range (← IO.ofExcept op.inputs).length).map fun i => s!"x{i}"
      let sig ← IO.ofExcept (Vive.Source.Ambient.signature op)
      let decl := String.intercalate " " (sig.formals.map (·.render))
      let args := String.intercalate " " (names ++ ["result"])
      let text := s!"ambient fn leaf = {tag}\nproc evaluate in {decl} ok = result err =\n  call leaf {args} ?\n  return ok\nend\n"
      let files : Vive.Source.Files := { texts := [("leaf.vive",text)] }
      let t ← IO.ofExcept (certifyFile files "evaluate")
      unless t.issued.leaves.length = 1 do throwError "missing ambient {tag}"
      let _ ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.certifyFile files "evaluate")
      count := count + 1
  IO.println s!"Certified the representation checks and matching C definitions for {count} ambient single instructions."

open Vive.IEEE.Ambient ViveProofs.Arithmetic.Ambient in
run_cmd do
  let sum := Event.binary .binary32 .add 0x3f800000 0x33c00000
  for (mode,result) in [(Mode.nearest, 0x3f800001), (.upward, 0x3f800001), (.downward, 0x3f800000), (.toZero, 0x3f800000)] do
    unless check mode sum result && (raised {} mode sum).inexact do
      throwError "incorrect directed result at 1 + 3 × 2^−25"
  let tiny := Event.binary .binary32 .mul 0x00800000 0x3f7fffff
  let flags := raised {} .nearest tiny
  unless check .nearest tiny 0x00800000 && flags.underflow && flags.inexact do
    throwError "lost tininess at the last midpoint below the minimum normal"
  let fused := Event.fma .binary32 0x3f800001 0x3f7ffffe 0xbf800000
  unless check .nearest fused 0xa8800000 && (raised {} .nearest fused) = {} do
    throwError "lost the exact fused result of (1+2^−23)(1−2^−23) − 1"
  IO.println "Checked directed rounding, tininess detection and a single-rounding fused result."

open Vive.IEEE.Ambient ViveProofs.Arithmetic.Ambient in
run_cmd do
  let e := Event.binary .binary32 .mul 0x80000001 0x3f800000
  for (reg,output,loss) in [(0x1f80,0x80000001,false), (0x1fc0,0x80000000,false),
      (0x9f80,0x80000000,true), (0x9fc0,0x80000000,false)] do
    let st := MXCSR.state reg
    let f := conditions {} st.subnormals st.mode e
    unless delivered st.subnormals st.mode e == output && f.inexact == loss && f.underflow == loss do
      throwError "incorrect signed minimum subnormal multiplied by one at MXCSR {reg}"
  IO.println "Checked independent input and output flushing of an exact subnormal product."

private def formulaClients := [
  ("ambient_f32/wide","evaluate64"), ("ambient_f32/policy","policy"),
  ("ambient_groups/groups","circle_bits"), ("ambient_groups/groups","position_bits"),
  ("ambient_groups/groups","below_bits"), ("ambient_groups/groups","envelope_bits"),
  ("ambient_groups/groups","scaled_bits")]

run_cmd do
  let mut count := 0
  for (path,root) in formulaClients do
    let files ← Vive.Source.load s!"../../core/tests/integration/{path}.vive"
    let c ← IO.ofExcept (ViveProofs.Renderer.Floating.Ambient.Leaves.certifyFile files root)
    let items := c.issued.leaves
    let num := items.countP fun ⟨_,v⟩ => match v with | .formulas .. => true | _ => false
    unless num > 0 do throwError "missing ambient formulas at {root}"
    count := count + num
  IO.println s!"Certified {count} expression handlers across {formulaClients.length} maintained clients."

run_cmd do
  let clients := [("ambient_f32/wide","evaluate64")] ++ formulaClients.filter (·.1 == "ambient_groups/groups")
  for (path,name) in clients do
    let files ← Vive.Source.load s!"../../core/tests/integration/{path}.vive"
    let t ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.certifyFile files name)
    let image := t.issued.image
    unless image.primitives.isEmpty && decide image.Forward do throwError "{name} needs ordinary floating arithmetic or a loop"
    if name == "evaluate64" then
      let u := t.issued.unit
      for (a,b) in [("  int64_t ", "  uint64_t "), ("(int64_t)(", "(int32_t)("),
          ("VV_IEEE_INTEGER_OPERAND(a0)", "a0"),
          ("(int32_t)(uint32_t)a0", "(uint32_t)a0"), ("(int64_t)a0", "(int32_t)(uint32_t)a0")] do
        let changed := {u with definitions := u.definitions.map (·.replace a b)}
        if (Vive.Core.Native.FloatingC.Hosted.inspect t.translation.selected.graph name
            (t.lowering.toModule.symbol name) changed).isOk then
          throwError "accepted the integer operand change {a} to {b}"
    IO.println s!"Certified {name} across {image.members.length} workers with at most {image.budget} transitions."

private def serviceProgram := String.intercalate "\n" [
  "places: word",
  "extern c fn load key -> bits = load_bits",
  "extern c fn save key bits -> status = save_bits",
  "ambient fn pair = f64.native_expr [x0 + 1.0, sin(x0)]",
  "pub fn observe key -> result",
  "  let value a b:f64",
  "  pattern := load(key)?",
  "  fp.from_bits value pattern",
  "  invoke pair value a b ?",
  "  result = save(a.bits, b.bits)?"]

run_cmd do
  let files : Vive.Source.Files := { texts := [("mixed.vive", serviceProgram)] }
  let t ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.certifyFile files "observe")
  let a := t.issued.image
  unless a.primitives.isEmpty && decide a.Forward do throwError "unexpected control flow or ordinary arithmetic in observe"
  IO.println s!"Certified load, a grouped ambient expression and save in one caller, within {a.budget} transitions."

run_cmd do
  let service : Vive.Source.Files := { texts := [("mixed.vive",serviceProgram)] }
  let groups ← Vive.Source.load "../../core/tests/integration/ambient_groups/groups.vive"
  let wide ← Vive.Source.load "../../core/tests/integration/ambient_f32/wide.vive"
  for (files,root) in [(wide,"evaluate64"),(service,"observe"),(groups,"below_bits")] do
    let request : Vive.Compiler.Rendered.Request := { symbol := "vive_entry", options.trusted := files.texts.map Prod.fst }
    let public_ ← IO.ofExcept (ViveProofs.Exports.Floating.Hosted.certifyFile files root request)
    let t := public_.artifact.call
    IO.println s!"Certified public {root}, input arity {t.arity}, worker count {t.image.members.length}."

run_cmd do
  for (file,root) in [("policy","policy"),("operations","evaluate")] do
    let files ← Vive.Source.load s!"../../core/tests/integration/ambient_f32/{file}.vive"
    let worker ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.optimizedFile files root)
    let req : Vive.Compiler.Rendered.Request := { symbol := "vive_" ++ root, options.trusted := files.texts.map Prod.fst }
    let public_ ← IO.ofExcept (ViveProofs.Exports.Floating.Hosted.optimizedFile files root req)
    let image := public_.proof.artifact.call.image
    let body := worker.issued.artifact.image
    unless image.primitives.isEmpty && body.primitives.isEmpty do throwError "unexpected ordinary IEEE operation"
    if root == "evaluate" then
      unless decide body.Forward do throwError "expected a termination certificate for {root}"
    IO.println s!"Certified {root} through optimized C worker and public entry ({image.root.pcs.length} root sites)."

run_cmd do
  let text := String.intercalate "\n" [
    "places: word",
    "table value u32",
    "  0 1065353216 2147483648",
    "ambient fn add = f32.add",
    "pub fn indexed val i -> result",
    "  let x z:f32",
    "  invoke value(i) ?",
    "  fp.from_bits x i ?",
    "  invoke add x x z ?",
    "  bits := z.bits",
    "  return bits >> 31"]
  let files : Vive.Source.Files := { texts := [("indexed.vive",text)] }
  let request : Vive.Compiler.Rendered.Request := { symbol := "vive_table", options.trusted := ["indexed.vive"] }
  discard <| IO.ofExcept (ViveProofs.Exports.Floating.Hosted.certifyFile files "indexed" request)

run_cmd do
  let text := String.intercalate "\n" [
    "places: word",
    "ambient fn add = f64.add",
    "pub fn ratio n d -> result",
    "  let q r:word, x y z:f64",
    "  divmod q r n d ?",
    "  fp.from_bits x q",
    "  fp.from_bits y r",
    "  invoke add x y z ?",
    "  return z.bits"]
  let request : Vive.Compiler.Rendered.Request := { symbol := "vive_ratio", options.trusted := ["divide.vive"] }
  for sparse in [false,true] do
    let source := if sparse then text.replace "fp.from_bits y r" "fp.from_bits y n" else text
    let files : Vive.Source.Files := { texts := [("divide.vive",source)] }
    let certificate ← IO.ofExcept (ViveProofs.Exports.Floating.Hosted.certifyFile files "ratio" request)
    let w := certificate.artifact.call.image
    unless w.root.worker.blocks.any (fun (_,b) => b matches .compound _) do
      throwError "missing scoped division"
    let size := w.root.worker.vars.length
    unless decide (size < w.proc.decl.slots.length) == sparse do throwError "unexpected division result layout"
    IO.println s!"Certified division feeding ambient addition ({size} physical cells for {w.proc.decl.slots.length} slots)."

run_cmd do
  let groups ← Vive.Source.load "../../core/tests/integration/ambient_groups/groups.vive"
  let predicate := String.intercalate "\n" [
    "ambient fn same = f64.eq",
    "pub proc matches in x:word y:word ok = err =",
    "  locals a:f64 b:f64 flag:word",
    "  fp.from_bits a x",
    "  fp.from_bits b y",
    "  call same a b flag ?",
    "  eq flag 1 ?",
    "  return ok",
    "end"]
  let file : Vive.Source.Files := { texts := [("test.vive",predicate)] }
  let tuples := ["position_bits","envelope_bits","circle_bits","scaled_bits"].map (groups,·)
  for (files,root) in (file,"matches") :: tuples do
    let request : Vive.Compiler.Rendered.Request := { symbol := "vive_entry", options.trusted := files.texts.map Prod.fst }
    let entry ← IO.ofExcept (ViveProofs.Exports.Floating.Tuple.certifyFile files root request)
    let c := entry.artifact.call
    IO.println s!"Certified {root} through public tuple publication with {c.header.width} results."

open Vive.C.Floating.Header in
run_cmd do
  let primary ← IO.FS.readFile "../../core/runtime/ieee.h"
  let half ← IO.FS.readFile "../../core/runtime/ieee_half.h"
  for cxx in [false,true] do
    for mantissa in [none,some 11,some 12] do
      let driver : Half.Compiler := { mantissa,maxExponent := some 16,cxx }
      let profile : Profile := { clang := true,builtinQuery := true,bitCast := true }
      let some _ := Half.inspect? profile driver primary half | throwError "binary16 feature binding failed for {repr driver}"
  let files ← Vive.Source.load "../../core/tests/integration/ambient_f32/half.vive"
  let req : Vive.Compiler.Rendered.Request := { symbol := "vive_half_bits", options.trusted := files.texts.map Prod.fst }
  let _ ← IO.ofExcept (ViveProofs.Exports.Floating.Hosted.certifyFile files "half_bits" req)
  IO.println "Certified both ambient half casts and their public wrapper across enabled and disabled compiler profiles."

open ViveProofs.Arithmetic.Ambient in
run_cmd do
  let cast := Vive.IEEE.Ambient.Half.Cast.narrow .strict
  let midpoint := BitVec.ofNat 32 0x3f801000
  for (mode,bits) in [(Mode.nearest,0x3c00),(.toZero,0x3c00),(.upward,0x3c01),(.downward,0x3c00)] do
    unless (Half.answer mode cast midpoint).toNat == bits && (Half.raised mode .after cast midpoint).inexact do
      throwError "wrong binary16 midpoint under {repr mode}"
  let edge := BitVec.ofNat 32 0x387ff800
  unless (Half.raised .nearest .before cast edge).underflow && !(Half.raised .nearest .after cast edge).underflow do
    throwError "wrong binary16 tininess at the first normal binade"

run_cmd do
  let text := String.intercalate "\n" [
    "places: word",
    "ambient fn add = f32.add",
    "extern c fn load key -> bits = load_bits",
    "pub fn pair n -> first second",
    "  let x y z:f32",
    "  pattern := load(n)?",
    "  fp.from_bits x pattern ?",
    "  invoke add x x y ?",
    "  fp.add z y x",
    "  return y.bits, z.bits"]
  let files : Vive.Source.Files := { texts := [("pair.vive",text)] }
  for mode in [true,false] do
    let symbol := "vive_pair"
    let request : Vive.Compiler.Rendered.Request :=
      { symbol, options := {trusted := ["pair.vive"], valueRoots := if mode then [symbol] else []} }
    let entry ← IO.ofExcept (ViveProofs.Exports.Floating.Tuple.certifyFile files "pair" request)
    let h := entry.artifact.call.header
    unless h.strict do throwError "expected IEEE admission before the pair's native addition"
    let swapped := h.text.replace "(!vv_ieee_admitted())" "(vv_ieee_admitted())"
    if (Vive.C.Floating.Parser.parseTuple swapped).isSome then throwError "accepted inverted IEEE admission"
    let p := entry.artifact.call.product
    let save := "vv_ieee_control aenv = vv_ieee_save();"
    let restore := "vv_ieee_restore(aenv);"
    let mutations : List (String → String) := [
      (·.replace restore "vv_ieee_restore(a0);"),
      fun body => (body.replace save "").replace restore ""]
    for emit in mutations do
      let changed := {p with unit := {p.unit with definitions := p.unit.definitions.map emit}}
      if (Vive.Compiler.RenderedFloating.Hosted.readTuple entry.artifact.target "pair" (.ok changed)).isOk then
        throwError "accepted an unprotected call before ordinary floating arithmetic"
