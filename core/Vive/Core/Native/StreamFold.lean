-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Native.PackedTranspose
import Vive.Core.Optimize.Loops.StreamFold

namespace Vive.Core.Native.StreamFold
open Loops.StreamFold (Plan Stream)

private def place (e : Emitter) (s : Stream) := match s.cell with
  | some (array,index) => s!"({e.place array}).data[{index}]"
  | none => e.place s.state

private def ptr (e : Emitter) (s : Stream) :=
  let off := if s.span.offset == 0 then "" else s!" + UINT64_C({s.span.offset})"
  e.place s.span.view ++ ".data" ++ off ++ " + pos * sizeof(cell)"

private def packed (lanes : List String) :=
  "VV_LITERAL(pack){" ++ String.intercalate ", " lanes ++ "}"

private structure Group where
  result : String
  seed : List String
  tile : List String
  tail : List String
  finish : String

private def applyInputMask (var : String) : Option Loops.StreamFold.InputMask → String
  | none => ""
  | some f =>
    let test := s!"(({var} & (cell)UINT64_C({f.mask})) >= (cell)UINT64_C({f.limit}))"
    s!"{var} &= (pack){test} | (cell)UINT64_C({f.keep}); "

private def group (e : Emitter) (op : IEEE.Binary) (ss : List Stream) (width chunk : Nat) : Group :=
  -- Duplicate a live lane to fill the pack. Its result and sticky flags
  -- agree with the original lane, including on exceptional inputs.
  let full := (ss ++ List.replicate (width-ss.length) ss.head!).zipIdx
  let keys := full.map (fun (s,_) => place e s)
  let reg := fun (stage row : Nat) => s!"tile_{stage}_{row}"
  let read := fun (dest : Nat → String) (ty : String) => full.map fun (s,i) =>
    s!"{ty} {dest i}; (memcpy)(&{dest i}, {ptr e s}, sizeof({ty}));"
  let suffix := if chunk == 0 then "" else toString chunk
  let key := "keys" ++ suffix
  let acc := "acc" ++ suffix
  let left := applyInputMask "prev" ss.head!.left
  let right := applyInputMask "next" ss.head!.right
  let update := fun (v : String) =>
    if left.isEmpty && right.isEmpty then s!"{acc} = {acc} {op.symbol} (vec){v};"
    else "{" ++ s!"pack prev = (pack){acc}, next = (pack){v}; {left}{right}{acc} = (vec)prev {op.symbol} (vec)next;" ++ "}"
  let tile := (List.range width).map (fun i => update (reg width.log2 (PackedTranspose.column width.log2 i)))
  let scalar := fun (i : Nat) => s!"t{i}"
  let tail := packed ((List.range width).map scalar)
  { result := s!"pack result{chunk};"
    seed := [s!"pack {key} = " ++ packed keys ++ ";",
      s!"vec {acc} = VV_IEEE_HOLD(VV_IEEE_FLOAT_REGISTER, env, (vec){key});"]
    tile := read (reg 0) "pack" ++ (PackedTranspose.zip width reg).toList ++ tile
    tail := read scalar "cell" ++ [update tail]
    finish := s!"result{chunk} = (pack)VV_IEEE_EVAL({acc});" }

-- One common lap keeps all independent accumulator dependencies in flight.
private def schedule (groups : List Group) (width : Nat) : List String :=
  let run := fun field : Group → List String => match groups with
    | [g] => field g
    | _ => groups.flatMap (fun g => ["{"] ++ field g ++ ["}"])
  groups.map (·.result) ++ ["{", "size_t pos = initial;"] ++ groups.flatMap (·.seed) ++
    [s!"for (; stop - pos >= {width}; pos += {width}) " ++ "{"] ++ run Group.tile ++
    ["}", "for (; pos < stop; ++pos) {"] ++ run Group.tail ++ ["}"] ++ groups.map (·.finish) ++ ["}"]

-- Four 128-bit accumulators leave room for the current tile and its
-- transposed columns. Balance the last batch across the other loops.
private def batches (groups : Array Group) (width : Nat) : List String :=
  let loops := (groups.size + 3) / 4
  (List.range loops).flatMap fun i =>
    let first := i * groups.size / loops
    let stop := (i + 1) * groups.size / loops
    schedule (groups.extract first stop).toList width

-- A block of bitwise positive zeros leaves positive-zero accumulators
-- unchanged. Skip whole blocks, then locate the first live 64-bit word.
private def skipZeros (e : Emitter) (p : Plan e.effects e.proc region) : List String :=
  let rows := p.streams.toList
  let seed := String.intercalate " | " (rows.map (place e))
  let read := rows.map fun s =>
    s!"(memcpy)(&row, {ptr e s} + j * sizeof(row), sizeof(row)); bits |= row;"
  let blocks := fun (step : Nat) =>
    [s!"for (; stop - pos >= {step} * n; pos += {step} * n) " ++ "{",
      "probe bits = {0}, row;", s!"for (size_t j = 0; j < {step}; ++j) " ++ "{"] ++ read ++
    ["}", "uint64_t mask = (uint64_t)__builtin_convertvector(bits != (probe){0}, flags);"] ++
    (if step == 1 then ["if (mask) { pos += (__builtin_ctzll(mask) / 8) * (8 / sizeof(cell)); break; }"]
     else ["if (mask) break;"]) ++ ["}"]
  ["#if VV_HAS_BUILTIN(__builtin_convertvector)", "{",
   "typedef uint64_t probe __attribute__((vector_size(64)));",
   "typedef unsigned char flags __attribute__((vector_size(8)));",
   "const size_t n = sizeof(probe) / sizeof(cell);",
   s!"if (stop >= n && !({seed})) " ++ "{", "size_t pos = 0;"] ++
  blocks rows.length ++ blocks 1 ++
  ["if (pos == stop) {", s!"{e.place p.index} = stop; goto {Vive.C.label p.finish};", "}",
   "if (pos > initial) initial = pos;", "}", "}", "#endif"]

def render (e : Emitter) (p : Plan e.effects e.proc region) : Vive.C.Statement := Id.run do
  let bits := p.precision.width
  let real := if bits == 32 then "float" else "double"
  let width := 128/bits
  let index := e.place p.index
  let mut offsets : Std.HashMap Nat Nat := {}
  for s in p.streams do
    let v := s.span.view
    offsets := offsets.insert v (max (offsets.getD v 0) s.span.offset)
  let fits := offsets.toList.map fun (v,limit) =>
    let size := e.place v ++ ".len"
    if limit == 0 then s!"stop <= {size} / sizeof(cell)" else
    s!"({size} >= UINT64_C({limit}) && stop <= ({size} - UINT64_C({limit})) / sizeof(cell))"
  let full := !p.ambient && p.streams.size == width && (p.op matches .add) && p.startsAtFirstCells
  let trips := if full then [] else [s!"stop - initial >= {width}"]
  let checks := ["initial < stop"] ++ trips ++ fits ++
    if p.ambient then ["vv_ieee_ambient_lanes()"] else if e.admittedFP then [] else ["vv_ieee_admitted()"]
  let mut groups := #[]
  let mut masks := #[]
  let magnitude := if bits == 32 then "0x7fffffffu" else "0x7fffffffffffffffull"
  let infinity := if bits == 32 then "0x7f800000u" else "0x7ff0000000000000ull"
  for chunk in [:(p.streams.size+width-1)/width] do
    let i := chunk*width
    groups := groups.push (group e p.op (p.streams.extract i (i+width)).toList width chunk)
    masks := masks.push s!"(pack)((result{chunk} & {magnitude}) > {infinity})"
  -- All binary operators propagate NaNs. If the final state is a NaN,
  -- let the ordered loop resolve its sign and payload before any commit.
  let stores := p.streams.toList.zipIdx.map fun (s,i) =>
    s!"{place e s} = result{i/width}[{i%width}];"
  -- Volatile ambient updates and a complete seeded FP32 pack benefit
  -- from the transpose on both compilers.
  let skip := if full then skipZeros e p else []
  let compiler := if p.ambient || (full && bits == 32) then "" else " && !defined(__clang__)"
  let code := String.intercalate "\n" ([
    "#if " ++ Target.speed ++ compiler ++ " && defined(VV_IEEE_FLOAT_REGISTER) && VV_HAS_BUILTIN(__builtin_shufflevector) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__",
    "{", s!"typedef uint{bits}_t cell;",
    "typedef cell pack __attribute__((vector_size(16)));",
    s!"typedef {real} vec __attribute__((vector_size(16)));",
    (if skip.isEmpty then "const " else "") ++ s!"uint64_t initial = {index}, stop = {e.arg p.limit};",
    "if (" ++ String.intercalate " && " checks ++ ") {"] ++ skip ++
    ["const uint64_t env = vv_ieee_group();"] ++ batches groups width ++
    ["pack exceptional = " ++ String.intercalate " | " masks.toList ++ ";",
     "if (!(unsigned __int128)exceptional) {"] ++ stores ++
    [s!"{index} = stop; goto {Vive.C.label p.finish};", "}", "}", "}", "#endif"])
  return .text ("\n" ++ code)

end Vive.Core.Native.StreamFold
