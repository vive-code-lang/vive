-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Target
import Vive.Core.CByteIO
import Vive.Core.Native.Scan

/-! Lower a checked finite-FMA loop and its caller admission. -/
namespace Vive.Core.Native
open Vive.C (Statement label go)

def Emitter.finitePrelude (e : Emitter) (c : FiniteFma.Caller) : Statement := Id.run do
  let n := e.place c.bound
  let views := [e.place c.left, e.place c.right]
  let affordable := views.map fun v => v ++ ".len / 256 <= " ++ n
  let scans := views.map fun v => Scan.Kernel.finite.symbol e.toModule ++ "(VV_LITERAL(vv_bytes){" ++ v ++ ".data, " ++ v ++ ".len})"
  let test := String.intercalate " && " ([n ++ " >= 8"] ++ affordable ++ scans)
  return .whenTarget Target.finiteFma ("  const bool vv_finite_inputs = " ++ test ++ ";")

def Emitter.finiteLoop (e : Emitter) (row : FiniteFma.Row) (original : Statement) : Statement := Id.run do
  let left := e.place row.left
  let right := e.place row.right
  let first := e.place row.first
  let second := e.place row.second
  let n := e.place row.count
  let variables := row.accumulators.map e.place
  let lanes := variables.length
  let stride := 4 * lanes
  let interval := fun (i v : String) =>
    s!"{i} <= {v}.len && {n} <= ({v}.len - {i}) / {stride}"
  let test := String.intercalate " && " [n ++ " != 0", "((" ++ first ++ " | " ++ second ++ ") & 3) == 0",
    interval first left, interval second right]
  let pack := fun fields => "VV_LITERAL(pack_words){" ++ String.intercalate ", " fields ++ "}"
  let load := fun view pos => pack <| (List.range lanes).map fun lane =>
    readValue .u32le (s!"{view}.data + {pos} + group * {stride} + {4*lane}")
  let stores := variables.zipIdx.map fun (v,k) => s!"{v} = bits[{k}];"
  let advance := [s!"{first} += {stride} * {n};", s!"{second} += {stride} * {n};", n ++ " = 0;"]
  let fast := Statement.text (String.intercalate "\n" ([
    "if (" ++ test ++ ") {",
    s!"typedef uint32_t pack_words __attribute__((ext_vector_type({lanes})));",
    s!"typedef float pack_f32 __attribute__((ext_vector_type({lanes})));",
    "pack_words bits = " ++ pack variables ++ ";",
    "if (!__builtin_reduce_or((bits & 0x7f800000u) == 0x7f800000u)) {",
    "pack_f32 acc = (pack_f32)bits;",
    s!"for (uint64_t group = 0; group < {n}; ++group) " ++ "{",
    s!"  acc = __builtin_elementwise_fma((pack_f32){load left first}, (pack_f32){load right second}, acc);",
    "}", "bits = (pack_words)acc;"] ++ stores ++ advance)) ++ "\n" ++ go row.finish ++ "\n}\n}"
  return fast ++ Statement.mark (label row.head ++ "_scalar") ++ " " ++ original

end Vive.Core.Native
