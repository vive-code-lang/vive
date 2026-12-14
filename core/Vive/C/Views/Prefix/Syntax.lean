-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Network
import Vive.C.Views.Lanes.Window

/-! Read an in-place prefix over a byte window. Keep the actual
    padding and shuffle indices from every vector statement. -/
namespace Vive.C.Views.Prefix
open Scalar (Place)
open Lanes (Window word)
open Read (accept arg expect skip next)

inductive Start where
  | carry | zero | one | twice
  deriving Repr, DecidableEq

structure Relation where
  cmp : Core.IR.Cmp
  swap : Bool
  invert : Bool
  deriving Repr, DecidableEq

structure Plan where
  window : Window
  state : Place
  start : Start
  negate : Bool
  vector : Network
  fallback : String
  relation : Option Relation := none
  deriving Repr, DecidableEq

private def indices : Read Positions := do
  let xs ← (List.range 16).mapM fun _ => do
    let .symbol "," :: .number i :: rest ← get | failure
    set rest
    pure i
  skip ");"
  return xs

private def rounds (head tail : String) (pairs : Bool) : Read (List Positions) := do
  let stages ← (List.range 4).mapM fun _ => do
    skip head
    let xs ← indices
    if pairs then
      skip "p &= __builtin_shufflevector(p,~zero"
      guard ((← indices) == xs)
    pure xs
  skip tail
  return stages

private def bin : String → Option Core.IR.Bin
  | "+" => some .add | "*" => some .mul | "|" => some .bor | "^" => some .xor
  | _ => none

private abbrev at_ (w : Window) := Scalar.Expr.binary .add (word (.field w.source "data")) (word w.cursor)

private def initial (w : Window) : Read Start := do
  if !(← accept "if (!") then return .carry
  expect "" (word w.cursor)
  if ← accept ") prev = zero;" then return .zero
  if ← accept ") prev = (zero + 1);" then return .one
  expect ") { uint8_t first; (memcpy)(&first," (at_ w)
  skip ", sizeof(first)); prev = zero + (uint8_t)(first + first); }"
  return .twice

private def opening (w : Window) : Read (Place × Start × Bool) := do
  let .symbol "#if !defined(VV_LANES_PORTABLE) && VV_HAS_BUILTIN(__builtin_shufflevector)" ← next | failure
  let condition ← arg "if ("
  let .load (.outer state) ← arg ") { typedef uint8_t V __attribute__((vector_size(16))); const V zero = {0}; V prev = zero + (uint8_t)" | failure
  skip ";"
  let count := Scalar.Expr.binary .ge (word (.name "lane_count")) (.literal .int 16)
  let pairs := condition != count
  let visible := Read.visible (["capacity","available","lane_count","V","zero","prev","first","x","out"] ++
    if pairs then ["g","p","second"] else [])
  guard ([state,w.cursor,w.source].all visible && w.limit.allowed visible)
  if pairs then
    let bit := Scalar.Expr.binary .le (word state) (.literal .int 1)
    if condition == .andAlso count bit then return (state,.carry,true)
    guard (condition == .andAlso count (.orElse (.unary .logicalNot (word w.cursor)) bit))
    return (state,.zero,true)
  return (state,← initial w,false)

/-- On a raw first cell the third comparison supplies the second lane. -/
private def compared (dst input : String) : Read Relation := do
  skip "{ const V lv0 = x; const V lv1 = ((V)("
  let swap := (← get).head? == some (.name "lv0")
  skip (if swap then "lv0" else input)
  let .symbol op ← next | failure
  let cmp : Core.IR.Cmp ← match op with
    | "==" | "!=" => pure .eq | "<" => pure .lt | "<=" => pure .le | _ => failure
  skip (if swap then input else "lv0")
  skip ") & (zero + (uint8_t)UINT64_C(1)));"
  guard ((← Read.named) == dst)
  skip "= lv1; }"
  return ⟨cmp,swap,op == "!="⟩

private def predicate (w : Window) (start : Start) : Read (Relation × List Positions) := do
  skip "V g, p;"
  let rel ← compared "g" "zero"
  guard ((← compared "p" "(zero + 1)") == rel)
  skip "p = -(p ^ g);"
  if start == .zero then
    expect "if (!" (word w.cursor)
    skip ") { V second;"
    guard ((← compared "second" "(zero + x[0])") == rel)
    skip "g[0] = x[0]; g[1] = second[1]; p[0] = p[1] = 0; }"
  skip "x = g;"
  return (rel,← rounds "x ^= p & __builtin_shufflevector(x,zero" "x ^= p & prev;" true)

private def middle : Read (Core.IR.Bin × List Positions) := do
  let some (.symbol s :: _) := Scalar.Header.consume "x = x" (← get) | failure
  let some op := bin s | failure
  let head := "x = x " ++ s ++ " "
  let pad := if op matches .mul then "(zero + 1)" else "zero"
  return (op,← rounds (head ++ "__builtin_shufflevector(x," ++ pad) (head ++ "prev;") false)

private def body (w : Window) (start : Start) (pairs : Bool) : Read (Option Relation × Bool × Network) := do
  expect "do { V x; (memcpy)(&x," (at_ w)
  skip ", sizeof(V));"
  let (rel,neg,op,stages) ← if pairs then do
    let (c,stages) ← predicate w start
    pure (some c,false,Core.IR.Bin.xor,stages)
  else do
    let neg ← accept "x = -x;"
    let (op,stages) ← middle
    pure (none,neg,op,stages)
  expect "const V out = x; (memcpy)(" (at_ w)
  skip ", &out, sizeof(V)); prev = __builtin_shufflevector(x,x"
  let network := Network.mk ⟨16,stages.toArray,← indices⟩ .u8 op (if op matches .mul then 1 else 0)
  return (rel,neg,network)

def read (w : Window) : Read Plan := do
  let (state,start,pairs) ← opening w
  let (rel,neg,network) ← body w start pairs
  expect "" (word w.cursor)
  expect "+= 16; lane_count -= 16; } while (lane_count >= 16);" (word state)
  skip "= (uint8_t)(prev[0]); }"
  guard ((← next) == .symbol "#endif")
  return ⟨w,state,start,neg,network,← w.after,rel⟩

end Vive.C.Views.Prefix
