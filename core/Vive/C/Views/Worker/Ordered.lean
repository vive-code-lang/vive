-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Bounded

/-! Read a scoped loop-count test. The true edge enters the labeled
    copy inside the scope and the false edge falls through to the
    first label after its two closing braces. The count variable
    has no uses in the copied blocks. -/
namespace Vive.C.Views
open Scalar (Expr Tokens)

structure Ordered where
  count : Expr
  minimum : UInt64
  maximum : UInt64
  yes : String
  no : String
  deriving DecidableEq, Repr

def Ordered.edges (t : Ordered) : Edges := ⟨t.yes,t.no⟩

namespace Ordered

def takes (g : Ordered) (n : UInt64) := decide (g.minimum ≤ n ∧ n ≤ g.maximum)

def choose (g : Ordered) (get : Scalar.Lookup) : Option String := do
  let n ← value get g.count
  return if g.takes n then g.yes else g.no

def constant : Tokens → Option (UInt64 × Tokens)
  | .name "UINT64_C" :: .symbol "(" :: .number k :: .symbol ")" :: rest =>
    if k < UInt64.size then some (k.toUInt64,rest) else none
  | _ => none

def start : Tokens → Option Tokens
  | .symbol "{" :: .name "uint64_t" :: .name "laps" :: .symbol ";" :: .name "if" :: .symbol "(" :: ts => some ts
  | _ => none

def limits (tokens : Tokens) : Option (Expr × UInt64 × UInt64 × Tokens) := do
  let .symbol "(" :: .name "laps" :: .symbol "=" :: ts := tokens | none
  let (count,.symbol "," :: .name "true" :: .symbol ")" :: .symbol "&&" ::
    .name "laps" :: .symbol ">=" :: rest) ← Scalar.Parser.expression {} ts | none
  let (lo,rest) ← constant rest
  let (hi,rest) ← match rest with
    | .symbol "&&" :: .name "laps" :: .symbol "<=" :: rest => constant rest
    | rest => some (UInt64.size.pred.toUInt64,rest)
  return (count,lo,hi,rest)

def interval (tokens : Tokens) := (start tokens).bind limits

private def closing : Nat → Tokens → Option Tokens
  | _,[] => none
  | n,.symbol "{" :: rest => closing (n+1) rest
  | 0,.symbol "}" :: rest => some (.symbol "}" :: rest)
  | n+1,.symbol "}" :: rest => closing n rest
  | n,_ :: rest => closing n rest

def destinations (ts : Tokens) : Option (Edges × Tokens) := do
  let .symbol "{" :: rest := ts | none
  let (yes,body) ← Scalar.Parser.jump rest
  let tail ← closing 0 body
  let .symbol "}" :: .symbol "}" :: .name no :: .symbol ":" :: _ := tail | none
  let inside := body.take (body.length - tail.length)
  guard (!inside.contains (.name "laps"))
  return (⟨yes,no⟩,inside ++ tail.drop 2)

def body (count : Expr) (minimum maximum : UInt64) (ts : Tokens) : Option (Ordered × Tokens) := do
  let .symbol ")" :: rest := ts | none
  let (edges,tail) ← destinations rest
  return (⟨count,minimum,maximum,edges.yes,edges.no⟩,tail)

def parse (ts : Tokens) : Option (Ordered × Tokens) := do
  let (count,lo,hi,rest) ← interval ts
  body count lo hi rest

end Ordered
end Vive.C.Views
