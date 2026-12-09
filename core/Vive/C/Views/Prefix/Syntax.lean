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

structure Plan where
  window : Window
  state : Place
  start : Start
  negate : Bool
  vector : Network
  fallback : String
  deriving Repr, DecidableEq

private def indices : Nat → Tokens → Option (Positions × Tokens)
  | 0, ts => do return ([], ← consume ");" ts)
  | n+1, .symbol "," :: .number i :: ts => do
    let (is,rest) ← indices n ts
    return (i::is,rest)
  | _, _ => none

private def rounds (width : Nat) (s : String) (pad : String) : Nat → Tokens → Option (List Positions × Tokens)
  | 0, ts => do return ([], ← consume ("x = x " ++ s ++ " prev;") ts)
  | k+1, ts => do
    let ts ← consume ("x = x " ++ s ++ " __builtin_shufflevector(x," ++ pad) ts
    let (xs,ts) ← indices width ts
    let (others,ts) ← rounds width s pad k ts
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
private def outer : Place → Bool
  | .name s | .deref (.name s) => !["capacity","available","lane_count","V","zero","prev","first","x","out"].contains s
  | _ => false

private def opening (ts : Tokens) : Option (Window × Place × Start × Tokens) := do
  let (w, .symbol "#if !defined(VV_LANES_PORTABLE) && VV_HAS_BUILTIN(__builtin_shufflevector)" :: ts) ← Lanes.window ts | none
  let ts ← consume "if (lane_count >= 16) { typedef uint8_t V __attribute__((vector_size(16))); const V zero = {0}; V prev = zero + (uint8_t)" ts
  let (.load (.outer state),ts) ← Scalar.Parser.expression {} ts | none
  guard ([state,w.cursor,w.source].all outer)
  if let .arg stop := w.limit then guard (outer stop)
  let (start,ts) ← initial w (← consume ";" ts)
  return (w,state,start,ts)

private def middle (ts : Tokens) : Option (Core.IR.Bin × List Positions × Tokens) := do
  let .symbol s :: _ ← consume "x = x" ts | none
  let op ← bin s
  let ones := op matches .mul
  let (stages,ts) ← rounds 16 s (if ones then "(zero + 1)" else "zero") 4 ts
  return (op,stages,ts)

private def body (w : Window) (ts : Tokens) : Option (Bool × Network × Tokens) := do
  let ts ← expected (at_ w) (← consume "do { V x; (memcpy)(&x," ts)
  let ts ← consume ", sizeof(V));" ts
  let neg := consume "x = -x;" ts
  let ts := neg.getD ts
  let (op,stages,ts) ← middle ts
  let ts ← expected (at_ w) (← consume "const V out = x; (memcpy)(" ts)
  let ts ← consume ", &out, sizeof(V)); prev = __builtin_shufflevector(x,x" ts
  let (broadcast,ts) ← indices 16 ts
  let network := Network.mk ⟨16,stages.toArray,broadcast⟩ .u8 op (if op matches .mul then 1 else 0)
  return (neg.isSome,network,ts)

def read (ts : Tokens) : Option (Plan × Tokens) := do
  let (w,state,start,ts) ← opening ts
  let (neg,network,ts) ← body w ts
  let ts ← expected (word w.cursor) ts
  let ts ← consume "+= 16; lane_count -= 16; } while (lane_count >= 16);" ts
  let ts ← expected (word state) ts
  let .symbol "#endif" :: ts ← consume "= (uint8_t)(prev[0]); }" ts | none
  let rest ← w.after ts
  let .name fallback :: .symbol ":" :: _ := rest | none
  return (⟨w,state,start,neg,network,fallback⟩,rest)

end Vive.C.Views.Prefix
