-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Network
import Vive.C.Views.Lanes.Window

/-! Read an in-place prefix over a byte window. Keep the actual
    padding and shuffle indices from every vector statement. -/
namespace Vive.C.Views.Prefix
open Scalar (Place Tokens)
open Scalar.Header (consume)
open Lanes (Window word expected)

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

private def indices : Nat → Tokens → Option (Positions × Tokens)
  | 0, ts => do return ([], ← consume ");" ts)
  | n+1, .symbol "," :: .number i :: ts => do
    let (is,rest) ← indices n ts
    return (i::is,rest)
  | _, _ => none

private def rounds (head tail : String) (pairs : Bool) : Nat → Tokens → Option (List Positions × Tokens)
  | 0, ts => do return ([], ← consume tail ts)
  | k+1, ts => do
    let (xs,ts) ← indices 16 (← consume head ts)
    let ts ← if pairs then do
      let (ys,rest) ← indices 16 (← consume "p &= __builtin_shufflevector(p,~zero" ts)
      guard (ys == xs)
      pure rest
    else pure ts
    let (others,ts) ← rounds head tail pairs k ts
    return (xs::others,ts)

private def bin : String → Option Core.IR.Bin
  | "+" => some .add | "*" => some .mul | "|" => some .bor | "^" => some .xor
  | _ => none

private abbrev at_ (w : Window) := Scalar.Expr.binary .add (word (.field w.source "data")) (word w.cursor)

private def initial (w : Window) (ts : Tokens) : Option (Start × Tokens) := do
  let some ts := consume "if (!" ts | return (.carry,ts)
  let ts ← consume ")" (← expected (word w.cursor) ts)
  if let some rest := consume "prev = zero;" ts then return (.zero,rest)
  if let some rest := consume "prev = (zero + 1);" ts then return (.one,rest)
  let ts ← expected (at_ w) (← consume "{ uint8_t first; (memcpy)(&first," ts)
  return (.twice, ← consume ", sizeof(first)); prev = zero + (uint8_t)(first + first); }" ts)

/-- Exclude the local identifiers declared by the preheader, even
    when a worker name would be hidden in only one nested scope. -/
private def outer (pair : Bool) : Place → Bool
  | .name s | .deref (.name s) => !["capacity","available","lane_count","V","zero","prev","first","x","out"].contains s &&
      !(pair && ["g","p","second"].contains s)
  | _ => false

private def opening (ts : Tokens) : Option (Window × Place × Start × Bool × Tokens) := do
  let (w, .symbol "#if !defined(VV_LANES_PORTABLE) && VV_HAS_BUILTIN(__builtin_shufflevector)" :: ts) ← Lanes.window ts | none
  let (condition,ts) ← Scalar.Parser.expression {} (← consume "if (" ts)
  let ts ← consume ") { typedef uint8_t V __attribute__((vector_size(16))); const V zero = {0}; V prev = zero + (uint8_t)" ts
  let (.load (.outer state),ts) ← Scalar.Parser.expression {} ts | none
  let ts ← consume ";" ts
  let count := Scalar.Expr.binary .ge (word (.name "lane_count")) (.literal .int 16)
  let pairs := condition != count
  guard ([state,w.cursor,w.source].all (outer pairs))
  if let .arg stop := w.limit then guard (outer pairs stop)
  if pairs then
    let bit := Scalar.Expr.binary .le (word state) (.literal .int 1)
    if condition == .andAlso count bit then return (w,state,.carry,true,ts)
    guard (condition == .andAlso count (.orElse (.unary .logicalNot (word w.cursor)) bit))
    return (w,state,.zero,true,ts)
  let (start,ts) ← initial w ts
  return (w,state,start,false,ts)

/-- Each of the two samples compares the loaded cell with a broadcast.
    On a raw first cell the third sample supplies the second lane. -/
private def compared (dst input : String) (ts : Tokens) : Option (Relation × Tokens) := do
  let ts ← consume "{ const V lv0 = x; const V lv1 = ((V)(" ts
  let swap := ts.head? == some (.name "lv0")
  let .symbol op :: ts ← consume (if swap then "lv0" else input) ts | none
  let cmp : Core.IR.Cmp ← match op with
    | "==" | "!=" => some .eq | "<" => some .lt | "<=" => some .le | _ => none
  let ts ← consume (if swap then input else "lv0") ts
  return (⟨cmp,swap,op == "!="⟩,← consume (") & (zero + (uint8_t)UINT64_C(1))); " ++ dst ++ " = lv1; }") ts)

private def predicate (w : Window) (start : Start) (ts : Tokens) : Option (Relation × List Positions × Tokens) := do
  let (rel,ts) ← compared "g" "zero" (← consume "V g, p;" ts)
  let (second,ts) ← compared "p" "(zero + 1)" ts
  guard (rel == second)
  let ts ← consume "p = -(p ^ g);" ts
  let ts ← if start == .zero then do
    let ts ← expected (word w.cursor) (← consume "if (!" ts)
    let (raw,ts) ← compared "second" "(zero + x[0])" (← consume ") { V second;" ts)
    guard (rel == raw)
    consume "g[0] = x[0]; g[1] = second[1]; p[0] = p[1] = 0; }" ts
  else pure ts
  let (stages,ts) ← rounds "x ^= p & __builtin_shufflevector(x,zero" "x ^= p & prev;" true 4 (← consume "x = g;" ts)
  return (rel,stages,ts)

private def middle (ts : Tokens) : Option (Core.IR.Bin × List Positions × Tokens) := do
  let .symbol s :: _ ← consume "x = x" ts | none
  let op ← bin s
  let ones := op matches .mul
  let head := "x = x " ++ s ++ " "
  let (stages,ts) ← rounds (head ++ "__builtin_shufflevector(x," ++ if ones then "(zero + 1)" else "zero")
    (head ++ "prev;") false 4 ts
  return (op,stages,ts)

private def body (w : Window) (start : Start) (pairs : Bool) (ts : Tokens) :
    Option (Option Relation × Bool × Network × Tokens) := do
  let ts ← expected (at_ w) (← consume "do { V x; (memcpy)(&x," ts)
  let ts ← consume ", sizeof(V));" ts
  let (rel,neg,op,stages,ts) ← if pairs then do
    let (c,stages,ts) ← predicate w start ts
    pure (some c,false,Core.IR.Bin.xor,stages,ts)
  else do
    let neg := consume "x = -x;" ts
    let (op,stages,ts) ← middle (neg.getD ts)
    pure (none,neg.isSome,op,stages,ts)
  let ts ← expected (at_ w) (← consume "const V out = x; (memcpy)(" ts)
  let ts ← consume ", &out, sizeof(V)); prev = __builtin_shufflevector(x,x" ts
  let (broadcast,ts) ← indices 16 ts
  let network := Network.mk ⟨16,stages.toArray,broadcast⟩ .u8 op (if op matches .mul then 1 else 0)
  return (rel,neg,network,ts)

def read (ts : Tokens) : Option (Plan × Tokens) := do
  let (w,state,start,pairs,ts) ← opening ts
  let (rel,neg,network,ts) ← body w start pairs ts
  let ts ← expected (word w.cursor) ts
  let ts ← consume "+= 16; lane_count -= 16; } while (lane_count >= 16);" ts
  let ts ← expected (word state) ts
  let .symbol "#endif" :: ts ← consume "= (uint8_t)(prev[0]); }" ts | none
  let rest ← w.after ts
  let .name fallback :: .symbol ":" :: _ := rest | none
  return (⟨w,state,start,neg,network,fallback,rel⟩,rest)

end Vive.C.Views.Prefix
