-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Exports.Conversion.BFloat16
import ViveProofs.Exports.Conversion.Binary16
import ViveProofs.Exports.Conversion.IntegerToF32
import ViveProofs.Exports.Conversion.Order
import ViveProofs.Exports.Floating.Exact
import ViveProofs.Exports.Floating.FromInteger
import ViveProofs.Exports.Floating.Integer
import ViveProofs.Exports.Floating.Runtime
import ViveProofs.Exports.Floating.SquareRoot
import ViveProofs.Renderer.Floating.Conversion.Signed
import ViveProofs.Renderer.Floating.Conversion.Unsigned
import ViveProofs.Renderer.Floating.Conversion.Truncation
import ViveProofs.Renderer.Floating.Conversion.Order
import ViveProofs.Renderer.Floating.Hosted.Optimized
import ViveProofs.Expressions.Reader

open ViveProofs.Expressions

run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/source_forms/packed_words.vive"
  discard <| IO.ofExcept (WordProcedure.certifyFile files "main")

open Vive.C.Floating.Header in
run_cmd
  let text ← IO.FS.readFile "../../core/runtime/ieee.h"
  let clang : Profile := {clang := true, gnu := true, builtinQuery := true, bitCast := true, elementSqrt := true}
  let mut headers : Array (Σ profile, Certificate profile text) := #[]
  for profile in #[{}, {gnu := true}, clang, {clang with noErrno := true}] do
    let some header := inspect? profile text | throwError "cannot parse IEEE helpers for {repr profile}"
    headers := headers.push ⟨profile, header⟩
  let mut count := 0
  let mut actions := 0
  for (path, roots) in [
      ("core/bench/ieee/sqrt.vive", ["root32", "root64"]),
      ("core/bench/scalar-inputs/inputs.vive", ["twice", "read_bits"]),
      ("core/design/ieee/consumers/number.vive", ["number_positive", "number_float"]),
      ("core/design/ieee/consumers/resample.vive", ["swr_neon_sum4"]),
      ("core/spec/examples/sqrt-owning.vive", ["root"]),
      ("core/spec/examples/sqrt-zero.vive", ["main"])] do
    let files ← Vive.Source.load ("../../" ++ path)
    for name in roots do
      let cert ← IO.ofExcept (ViveProofs.Renderer.Floating.certifyFile files name)
      for ⟨_, header⟩ in headers do
        let some _ := cert.issued.withHeader? header | throwError "cannot link IEEE helpers for {name}"
      count := count + 1
      actions := actions + cert.issued.image.source.actions.length
  let mix ← Vive.Source.load "../../core/bench/declarations/finite-float.vive"
  for width in Vive.Core.floatPrecisions do
    let name := "biquad_" ++ width.spelling ++ "_mix"
    let group ← IO.ofExcept (ViveProofs.Renderer.Floating.Group.certifyFile mix name)
    let graph := group.translation.selected.graph
    let some worker := graph.procs.find? (·.decl.sourceName == "biquad_mix")
      | throwError "missing selected biquad_mix worker for {name}"
    let issued ← IO.ofExcept (Vive.Core.Native.FloatingC.inspect graph group.lowering worker.decl.name)
    for ⟨_, header⟩ in headers do
      let some _ := issued.withHeader? header | throwError "cannot link IEEE helpers for {name}"
    count := count + 1
    actions := actions + issued.image.source.actions.length
  IO.println s!"Certified Reference and rendered C for {count} workers containing {actions} floating-point instructions with {headers.size} runtime profiles."

  let mut blocks := 0
  let mixed := [
    ("core/design/ieee/consumers/number.vive", "number_negative"),
    ("core/design/ieee/consumers/resample.vive", "swr_linear_f32_arm")]
  for (path, name) in mixed do
    let files ← Vive.Source.load ("../../" ++ path)
    let cert ← IO.ofExcept (ViveProofs.Renderer.Floating.Flow.certifyFile files name)
    for ⟨_, header⟩ in headers do
      let some _ := cert.issued.withHeader? header | throwError "cannot link IEEE helpers for {name}"
    unless decide cert.issued.Forward do throwError "expected a termination certificate for {name}"
    blocks := blocks + cert.issued.body.pcs.length
  IO.println s!"Certified {mixed.length} mixed workers with {blocks} control labels and input-independent termination."
  let files ← Vive.Source.load "../../core/std/float_int.vive"
  for name in ["f64_ceil_u64", "f64_trunc_u64"] do
    let cert ← IO.ofExcept (ViveProofs.Renderer.Floating.Flow.Optimized.certifyFile files name)
    let target := cert.issued.steps.image
    for ⟨_,header⟩ in headers do
      let some _ := target.withHeader? header | throwError "cannot link IEEE helpers for {name}"
    unless decide target.Forward do throwError "expected a termination certificate for {name}"
    IO.println s!"Certified {name} through optimization and {target.body.pcs.length} C blocks."

  let files ← Vive.Source.load "../../core/std/int_float.vive"
  let group ← IO.ofExcept (ViveProofs.Renderer.Floating.Group.certifyFile files "i64_to_f64")
  let image := group.issued.image
  let some _ := (Vive.Compiler.Correspondence.Conversion.signed .binary64).check? image.proc
    | throwError "expected a signed 64-bit conversion"
  unless image.singleResult && image.budget?.isSome do throwError "expected a unique, terminating i64_to_f64 result"
  for ⟨_,header⟩ in headers do
    let some _ := image.withHeader? header | throwError "cannot link IEEE helpers for i64_to_f64"
  IO.println "Certified signed nearest-even rounding from every i64_to_f64 input to the emitted result."

open Vive.Compiler.Correspondence.Conversion.FromInteger in
run_cmd do
  let integer ← Vive.Source.load "../../core/tests/integration/integers/precisions.vive"
  let signed ← Vive.Source.load "../../core/std/int_float.vive"
  let files : Vive.Source.Files := {texts := [("casts.vive",
    "pub fn byte(x:u8):f64 => f64(x)\npub fn twice(x:i64):f32 => f32(f64(x))\n" ++
    "pub fn sample(x:word):f32\n  unused := f64(x)\n  return f32(i16.from_bits(x))\n" ++
    "pub fn low(x:word):word\n  y := f32(u8.from_bits(x))\n  return y.bits\n" ++
    "pub fn twice_bits(x:word):f32 => f32(f64(i64.from_bits(x)))\n")]}
  for (src,name,p) in [(integer,"integer32",Vive.IEEE.Precision.binary32),(integer,"temperature32",.binary32),
                       (files,"byte",.binary64),(files,"twice",.binary32),(signed,"i64_to_f64",.binary64),
                       (files,"sample",.binary32),(files,"low",.binary32),(files,"twice_bits",.binary32)] do
    let c ← IO.ofExcept (ViveProofs.Exports.Floating.certifyFile src name {symbol := "vive_" ++ name})
    let expected := if ["twice","twice_bits"].contains name then none
      else some (p,["sample","low","i64_to_f64"].contains name)
    let actual := (recover? c.translation.selected.graph c.artifact.original).map fun
      | .declared precision _ => (precision,false)
      | .encoding precision _ => (precision,true)
    unless actual == expected do throwError "wrong rounding proof at {name}"
    if actual.isSome then
      unless c.artifact.call.image.singleResult do throwError "expected a unique result for {name}"
  IO.println "Certified single rounding of the declared integer and distinguished reinterpretation and two-step rounding."

run_cmd do
  let files ← Vive.Source.load "../../core/std/float_int.vive"
  for (name, up) in [("f64_ceil_u64", true), ("f64_trunc_u64", false)] do
    discard <| IO.ofExcept (ViveProofs.Renderer.Floating.Conversion.certifyUnsigned files name up)
  IO.println "Certified exact integer ceiling, truncation and refusal from every binary64 encoding through C."

run_cmd do
  let files ← Vive.Source.load "../../core/std/int32_rows_api.vive"
  let name := "integer_to_f32_bits"
  discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files name
    {symbol := "vive_" ++ name} ViveProofs.Arithmetic.IntegerToF32.schema)
  IO.println "Certified signed and unsigned binary32 conversion in all four explicit rounding modes."

open Vive.Compiler.Correspondence.Conversion.BFloat16 in
run_cmd do
  let mut count := 0
  for (file, raw, canonical, small) in [
      ("bfloat16_bits","bf16_bits_to_f32_bits","bf16_bits_to_canonical_f32_bits","f32_bits_to_bf16_bits"),
      ("bfloat16","widen_bits","widen_canonical","narrow")] do
    let files ← Vive.Source.load ("../../core/std/" ++ file ++ ".vive")
    let signed := if file == "bfloat16_bits" then
      [("f32_bits_to_signed_nan_bf16_bits", ViveProofs.Arithmetic.BFloat16.signedNarrowing)] else []
    for (name, schema) in [(raw, widen false), (canonical, widen true), (small, narrow)] ++ signed do
      let request := {symbol := "vive_" ++ name : ViveProofs.Exports.Request}
      discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files name request schema)
      count := count + 1
  IO.println s!"Certified all-input bfloat16 conversion laws on {count} emitted public C functions."

open Vive.Compiler.Correspondence.Conversion.Binary16 in
run_cmd do
  let files ← Vive.Source.load "../../core/std/binary16.vive"
  for (name, mode) in [("f16_bits_to_f32_bits", Policy.raw),
      ("f16_bits_to_quiet_f32_bits", .quiet), ("f16_bits_to_canonical_f32_bits", .canonical)] do
    let request := {symbol := "vive_" ++ name : ViveProofs.Exports.Request}
    discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files name request (widen mode))
  IO.println "Certified all three binary16 widening policies on their emitted public C functions."

open Vive.Compiler.Correspondence.Conversion.Binary16 in
run_cmd do
  let files ← Vive.Source.load "../../core/std/binary16.vive"
  for (source, p) in [("f32", Vive.IEEE.Precision.binary32), ("f64", .binary64)] do
    for (kind, raw) in [("", false), ("raw_", true)] do
      let name := source ++ "_bits_to_" ++ kind ++ "f16_bits"
      let request := {symbol := "vive_" ++ name : ViveProofs.Exports.Request}
      discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files name request (narrow p raw))
  IO.println "Certified all four binary16 narrowing policies on their emitted public C functions."

open Vive.Compiler.Correspondence.Conversion.Order in
run_cmd do
  let files ← Vive.Source.load "../../core/std/ieee_order.vive"
  for (prefix_, p) in [("f32", Vive.IEEE.Precision.binary32), ("f64", .binary64)] do
    let key := prefix_ ++ "_bits_compare_key"
    discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files key {symbol := "vive_" ++ key} (compareKey p))
    for (suffix_, op) in [("eq", Operation.eq), ("lt", .lt), ("le", .le), ("min_number", .min), ("max_number", .max)] do
      let name := prefix_ ++ "_bits_" ++ suffix_
      let request := {symbol := "vive_" ++ name : ViveProofs.Exports.Request}
      discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files name request (schema p op))
    for (suffix_, spec) in [("sort_key", sortKey p), ("from_sort_key", fromSortKey p)] do
      let name := prefix_ ++ "_bits_" ++ suffix_
      discard <| IO.ofExcept (ViveProofs.Exports.Conversion.certifyFile files name {symbol := "vive_" ++ name} spec)
  IO.println "Certified IEEE comparison keys, predicates, number extrema and reversible ranks on sixteen emitted public C functions."

private def checkExactEntry (files : Vive.Source.Files) (name : String)
    (spec : Vive.Compiler.Correspondence.Conversion.Schema n) : IO Unit := do
  let f ← IO.ofExcept (ViveProofs.Exports.Floating.certifyFile files name {symbol := "vive_" ++ name})
  let some _ := spec.program? f.translation.selected.graph f.artifact.original
    | throw <| IO.userError s!"different public result formula for {name}"
  if f.artifact.call.adapter.strict then throw <| IO.userError s!"unexpected control check on {name}"

open ViveProofs.Renderer.Floating in
run_cmd do
  let generic := "fn same<F:float>(x y:F):bool => x == y\n" ++
    "pub fn same32(x y:f32):bool => same(x,y)?\n"
  let eq ← IO.ofExcept (Hosted.optimizedFile {texts := [("same.vive",generic)]} "same32")
  let some _ := Conversion.Order.certify eq ⟨.eq,false,false⟩
    | throwError "missing strict equality law for a generic comparison"
  let fs ← Vive.Source.load "../../core/tests/integration/ieee_bits/order.vive"
  let neg ← IO.ofExcept (Hosted.optimizedFile fs "f64_not_le")
  let cmp := {op := .le, swapped := false, reversed := true : Vive.Surface.Comparison}
  let some order := Conversion.Order.certify neg cmp
    | throwError "missing negated ordering law"
  checkExactEntry fs "f64_not_le" (ViveProofs.Arithmetic.Order.Boolean.schema order.precision cmp order.generic)
  if (Conversion.Order.certify neg ⟨.lt,true,false⟩).isSome then
    throwError "confused !(x <= y) with x > y on unordered inputs"
  let zero := ViveProofs.Arithmetic.Order.Boolean.unarySchema .binary32 ⟨.eq,false,false⟩ false (.zero true)
  checkExactEntry fs "f32_is_zero" zero
  let unordered := ViveProofs.Arithmetic.Order.Boolean.unarySchema .binary64 ⟨.eq,false,true⟩ false .self
  let source := "pub fn unordered(x:f64):bool => x != x\n"
  checkExactEntry {texts := [("sample.vive",source)]} "unordered" unordered
  IO.println "Certified all-input typed IEEE equality and negated ordering on emitted C workers."

run_cmd do
  let src := "fn below<F:float>(x y:F, invert:bool):bool => (x < y) ^ invert\n" ++
    "pub fn compare(x y:f32, invert:bool):word => word(below(x,y,invert)?)\n"
  let c ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.optimizedFile {texts := [("order.vive",src)]} "compare")
  let unit := c.issued.artifact.unit
  let altered := {unit with definitions := unit.definitions.map (·.replace ")) < ((" ")) <= ((")}
  if (Vive.Core.Native.FloatingC.Hosted.inspect c.issued.target "compare" (c.lowering.toModule.symbol "compare") altered).isOk then
    throwError "accepted an altered Boolean comparison result"
  IO.println "Certified a strict comparison with a Boolean operand, private call and word result."

open ViveProofs.Exports.Floating in
run_cmd do
  let files : Vive.Source.Files := {texts := [("compare.vive","pub fn less(x y:f32):bool => x < y\n")]}
  let f ← IO.ofExcept (certifyFile files "less" {symbol := "vive_less"})
  let a := f.artifact
  let caller : Vive.C.Scalar.Store := fun _ => some ⟨.u64,some 17,true⟩
  for (x,want) in ([(0xbf800000,1),(0x80000000,0),(0x7fa12345,0)] : List (Vive.IEEE.Raw .binary32 × Int)) do
    let args := [Datum.fp .binary32 x,.fp .binary32 0]
    let .returned true out := run a.call true ViveProofs.Renderer.Floating.canonical args 0 caller 128
      | throwError "public comparison did not return"
    unless (out 0).bind (·.contents) == some want do throwError "invalid Boolean publication"
  let wrong := a.call.text.replace "uint64_t *result" "uint32_t *result"
  if (Vive.C.Floating.Parser.parseAdapter wrong).isSome then throwError "wrong public Boolean carrier"
  IO.println "Certified zero or one in the word destination of a Boolean comparison."

run_cmd do
  let files ← Vive.Source.load "../../core/tests/integration/ieee_bits/float_int_issuer.vive"
  let name := "f64_as_Count"
  let c ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.optimizedFile files name)
  let some cast := ViveProofs.Renderer.Floating.Conversion.Truncation.certify c
    | throwError "missing truncation law for a generic interval conversion"
  checkExactEntry files name (ViveProofs.Arithmetic.Conversion.Truncation.schema cast.precision cast.output cast.domain)
  IO.println "Certified the exact public store for a negated IEEE comparison and a checked interval conversion."
  let direct := "pub fn byte(x:f32):u8 => u8(x)?\n"
  let b ← IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.optimizedFile {texts := [("cast.vive",direct)]} "byte")
  let some _ := ViveProofs.Renderer.Floating.Conversion.Truncation.certify b
    | throwError "missing truncation law for a concrete octet conversion"
  let unit := c.issued.artifact.unit
  let altered := {unit with definitions := unit.definitions.map (·.replace "UINT64_C(4620693217682128896)" "UINT64_C(4621256167635550208)")}
  if (Vive.Core.Native.FloatingC.Hosted.inspect c.issued.target name (c.lowering.toModule.symbol name) altered).isOk then
    throwError "accepted a float conversion outside the declared integer range"
  let src := "pub fn scaled(x:f32, n:i8, k:word):i8 => (i8(x)? + n) << k\n" ++
    "pub fn zero(x:f32):f32 => x + f32(7 / 0)\n" ++
    "pub fn residue(x:f32,n:i8):f32 => x + f32(n % 0)\n" ++
    "pub fn divide(x:f32,d:word):f32\n  unused := 7 / d\n  return x + f32(7 / 2)\n" ++
    "pub fn roundtrip(n:u8):u8 => u8(f32(n))?\n" ++
    "pub fn too_large():u8\n  k:word := 256\n  return u8(k)?\n"
  let mixed := {texts := [("mixed.vive",src)] : Vive.Source.Files}
  let exports := ["scaled", "divide", "zero", "residue", "roundtrip"]
  for root in "too_large" :: exports do
    discard <| IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.optimizedFile mixed root)
  for root in exports do
    discard <| IO.ofExcept (ViveProofs.Exports.Floating.certifyFile mixed root {symbol := "vive_" ++ root})
  let integer ← Vive.Source.load "../../core/tests/integration/integers/precisions.vive"
  for root in ["integer64", "temperature32"] do
    discard <| IO.ofExcept (ViveProofs.Renderer.Floating.Hosted.optimizedFile integer root)
  IO.println "Certified checked truncation, folded word division, zero-divisor refusal, signed addition with a word shift count and an octet round trip."

open ViveProofs.Exports.Floating in
run_cmd do
  let src := "type Offset = range<-20,100,i8>\n" ++
    "pub fn shift(x:f32, n:Offset):i8 => i8(x + f32(n))?\n"
  let f ← IO.ofExcept (certifyFile {texts := [("shift.vive",src)]} "shift" {symbol := "vive_shift"})
  let a := f.artifact
  let caller : Vive.C.Scalar.Store := fun _ => some ⟨a.call.adapter.call.result,some 127,true⟩
  for (offset,want) in ([(-20,some (-21)),(-21,none),(101,none)] : List (Int × Option Int)) do
    let xs := [Datum.fp .binary32 0xbfa00000, .word (Vive.Core.intWord offset)]
    let .returned ok out := run a.call true ViveProofs.Renderer.Floating.canonical xs 0 caller 64
      | throwError "mixed interval wrapper did not return"
    unless ok == want.isSome && (out 0).bind (·.contents) == some (want.getD 127) do
      throwError "wrong public result for offset {offset}"
  let ds := a.product.unit.definitions.map (·.replace "(x1) > UINT64_C(100)" "(x0) > UINT64_C(100)")
  let corrupt := {a.product with unit := {a.product.unit with definitions := ds}}
  if (Vive.Core.Native.FloatingC.Export.inspect a.target "shift" corrupt).isOk then
    throwError "accepted a range check on the wrong public input"
  IO.println "Certified signed public inputs, guarded intervals and narrow mixed results."

private def arithmeticFiles (p : Vive.IEEE.Precision) (op : String) : Vive.Source.Files :=
  let ty := p.spelling
  let third := if op == "fma" then " z:" ++ ty else ""
  let args := if op == "fma" then "x y z" else "x y"
  let entry := s!"pub proc eval in x:{ty} y:{ty}{third} out?:{ty} ok = out err =\n  fp.{op} out {args}\n  return ok\nend\n"
  {texts := [("arithmetic.vive", entry)]}

open Vive.Compiler.Correspondence.Conversion in
private def checkPublicFloating (files : Vive.Source.Files) (name : String)
    (headers : Array (Σ profile, Vive.Core.Native.FloatingC.Export.Headers profile text envText)) (formula? : Option (Σ n : Nat, Schema n)) : IO Unit := do
  let request := { symbol := "vive_" ++ name : ViveProofs.Exports.Request }
  let c ← IO.ofExcept (ViveProofs.Exports.Floating.certifyFile files name request)
  let worker := c.artifact.call.image
  for ⟨profile, runtime⟩ in headers do
    let some _ := c.artifact.call.withRuntime? runtime
      | throw <| IO.userError s!"missing IEEE runtime binding for {name} on {repr profile.target}"
  unless c.artifact.stable && decide worker.Forward do throw <| IO.userError s!"expected terminating source correspondence for {name}"
  if let some ⟨_, s⟩ := formula? then
    let some _ := s.program? c.translation.selected.graph c.artifact.original
      | throw <| IO.userError s!"different numerical formula for {name}"

open Vive.Compiler.Correspondence.Conversion in
run_cmd do
  let text ← IO.FS.readFile "../../core/runtime/ieee.h"
  let envText ← IO.FS.readFile "../../core/runtime/ieee_control.h"
  let mut headers : Array (Σ profile, Vive.Core.Native.FloatingC.Export.Headers profile text envText) := #[]
  let targets := [Vive.C.Floating.Control.Target.x86, .arm, .riscv none, .riscv (some 32), .riscv (some 64), .riscv (some 128), .other]
  for target in targets do
    let profile : Vive.C.Floating.Header.Profile := { target }
    let some h := Vive.Core.Native.FloatingC.Export.headers? profile text envText
      | throwError "invalid runtime header on {repr target}"
    headers := headers.push ⟨profile, h⟩
  let roots := [
    ("core/bench/ieee/sqrt.vive", "root32", some (Floating.sqrt .binary32)),
    ("core/bench/ieee/sqrt.vive", "root64", some (Floating.sqrt .binary64)),
    ("core/spec/examples/sqrt-owning.vive", "root", some (Floating.sqrt .binary64)),
    ("core/std/int_float.vive", "i64_to_f64", some (signed .binary64)),
    ("core/std/float_int.vive", "f64_ceil_u64", some (unsigned true)),
    ("core/std/float_int.vive", "f64_trunc_u64", some (unsigned false)),
    ("core/design/ieee/consumers/number.vive", "number_positive", none),
    ("core/design/ieee/consumers/number.vive", "number_negative", none),
    ("core/design/ieee/consumers/number.vive", "number_float", none),
    ("core/design/ieee/consumers/resample.vive", "swr_neon_sum4", none),
    ("core/design/ieee/consumers/resample.vive", "swr_linear_f32_arm", none),
    ("core/spec/examples/sqrt-zero.vive", "main", none)]
  for (path, name, expr) in roots do
    let files ← Vive.Source.load ("../../" ++ path)
    checkPublicFloating files name headers (expr.map (fun s => ⟨1,s⟩))
  let mix ← Vive.Source.load "../../core/bench/declarations/finite-float.vive"
  for p in [Vive.IEEE.Precision.binary32, .binary64] do
    let name := "biquad_" ++ p.spelling ++ "_mix"
    checkPublicFloating mix name headers (some ⟨4, Floating.mix p⟩)
  let ops := [("add", Vive.IEEE.Binary.add), ("sub", .sub), ("mul", .mul), ("div", .div)]
  for p in [Vive.IEEE.Precision.binary32, .binary64] do
    for (code, op) in ops do
      checkPublicFloating (arithmeticFiles p code) "eval" headers (some ⟨2, Floating.binary p op⟩)
    checkPublicFloating (arithmeticFiles p "fma") "eval" headers (some ⟨3, Floating.fma p⟩)
  IO.println s!"Certified mixed public C result stores on {roots.length + 2} repository functions and both typed precisions for all five arithmetic operations on {targets.length} runtime profiles."

run_cmd do
  let body := "pub proc eval in x:f32 result?:f32 ok = result err =\n" ++
    "  locals t:word scale:f32 ratio:f32\n  set t 1\n  add t t 1\n  fp.of_word scale t\n" ++
    "  fp.div ratio x x\n  fp.mul scale ratio scale\n  fp.add result scale ratio\n  return ok\nend\n"
  let files := { texts := [("ratio.vive",body)] : Vive.Source.Files }
  let file ← IO.ofExcept (ViveProofs.Exports.Floating.certifyFile files "eval" {symbol := "vive_ratio"})
  let some form := file.artifact.common? | throwError "missing source and optimized payload comparison"
  unless form.kind == .nan .typed .binary32 && file.artifact.stable do
    throwError "expected permitted binary32 outputs for reused division result"
  IO.println "Certified the full IEEE result set through optimization of a reused binary32 quotient."
