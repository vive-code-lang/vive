-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Word

namespace Vive.C
open Core.IR

/-- Both forms use unsigned arithmetic. Clang can combine adjacent operations
    and choose the machine's vector width without any target-specific code. -/
private def laneExpr (op : LaneOp) (bits : Nat) (vector : Bool) : String :=
  let n := 64/bits
  let limit := if vector then s!"((L)UINT{bits}_MAX)" else s!"UINT{bits}_MAX"
  let shuffle := fun (src : String) (indices : List Nat) =>
    "__builtin_shufflevector(x, " ++ src ++ ", " ++ String.intercalate ", " (indices.map toString) ++ ")"
  match op with
  | .add => "x + y" | .sub => "x - y" | .mul => "x * y"
  | .addSat => s!"{limit} - x < y ? {limit} : x + y"
  | .subSat => "x < y ? 0 : x - y"
  | .min => "x < y ? x : y" | .max => "x < y ? y : x"
  | .absdiff => "(x < y ? y : x) - (x < y ? x : y)"
  | .avg => "(x & y) + ((x ^ y) >> 1)"
  | .avgUp => "(x | y) - ((x ^ y) >> 1)"
  | .shl => s!"x << (uint{bits}_t)(b & {bits-1})"
  | .shr => s!"x >> (uint{bits}_t)(b & {bits-1})"
  | .splat => s!"(uint{bits}_t)a"
  | .widenLo | .widenHi =>
    let start := if op == .widenLo then 0 else n/2
    if vector then shuffle "(L)0" ((List.range (n/2)).flatMap fun i => [i+start,n+i+start])
    else s!"(i & 1) ? 0 : a >> ((i/2 + {start}) * {bits})"
  | .pack =>
    if vector then shuffle "y" ((List.range n).map (2*·))
    else s!"(i < {n/2} ? a : b) >> ((i % {n/2}) * {bits*2})"
  | .sum => if vector then "__builtin_reduce_add(__builtin_convertvector(x, W))" else "x"
  | .dot =>
    if vector then "__builtin_reduce_add(__builtin_convertvector(__builtin_convertvector(x, W) * __builtin_convertvector(y, W), S))"
    else "x * y"

/-- Only operations present in this translation unit need a helper. Scalar
    shifts define the order of packed fields independently of memory byte order. -/
def laneHelper (namePrefix : String) (op : LaneOp) (width : LaneWidth) : String := Id.run do
  let bits := width.bits
  let n := 64 / bits
  let vec := fun (w : Nat) (name : String) =>
    s!"  typedef uint{w}_t {name} __attribute__((ext_vector_type({n})));"
  let reduce := op == .sum || op == .dot
  let mut out := #[s!"static inline uint64_t {laneName namePrefix op width}(uint64_t a, uint64_t b) " ++ "{"]
  if op.unary then out := out.push "  (void)b;"
  out := out ++ #["#if defined(__clang__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ && !defined(VV_LANES_PORTABLE)", vec bits "L"]
  if reduce then out := out.push (vec (2*bits) "W")
  if op == .dot then out := out.push (vec (min 64 (4*bits)) "S")
  let operands := if op == .splat then []
    else if op.unary || op == .shl || op == .shr then [("x","a")]
    else [("x","a"),("y","b")]
  for (localName,arg) in operands do
    out := out.push s!"  L {localName}; __builtin_memcpy(&{localName}, &{arg}, sizeof {arg});"
  let expr := laneExpr op bits true
  if reduce then out := out.push s!"  return {expr};"
  else
    out := out ++ #[s!"  L z = {expr};", "  uint64_t r; __builtin_memcpy(&r, &z, sizeof r); return r;"]
  out := out ++ #["#else", "  uint64_t r = 0;", s!"  for (unsigned i = 0; i < {n}; ++i) " ++ "{"]
  unless op == .pack || op == .widenLo || op == .widenHi do
    for (localName,arg) in operands do
      out := out.push s!"    const uint64_t {localName} = (uint{bits}_t)({arg} >> (i * {bits}));"
  let expr := laneExpr op bits false
  if reduce then out := out.push s!"    r += {expr};"
  else out := out.push s!"    r |= (uint64_t)(uint{bits}_t)({expr}) << (i * {bits});"
  return String.intercalate "\n" ((out ++ #["  }", "  return r;", "#endif", "}"]).toList)

end Vive.C
