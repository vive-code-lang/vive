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

/-- Splice the guarded labels into the outer scope. References to the
    guard's local count would escape its lifetime in the flattened body. -/
private def closing (yes : String) (inside : Tokens) : Nat → Tokens → Option (Edges × Tokens)
  | 0,.symbol "}" :: .symbol "}" :: rest@(.name no :: .symbol ":" :: _) =>
    some (⟨yes,no⟩,inside.reverseAux rest)
  | 0,.symbol "}" :: _ | _,.name "laps" :: _ | _,[] => none
  | n,t :: rest =>
    let depth := if t == .symbol "{" then n+1 else if t == .symbol "}" then n-1 else n
    closing yes (t :: inside) depth rest

def destinations (ts : Tokens) : Option (Edges × Tokens) := do
  let .symbol "{" :: rest := ts | none
  let (yes,body) ← Scalar.Parser.jump rest
  closing yes [] 0 body

def body (count : Expr) (minimum maximum : UInt64) (ts : Tokens) : Option (Ordered × Tokens) := do
  let .symbol ")" :: rest := ts | none
  let (edges,tail) ← destinations rest
  return (⟨count,minimum,maximum,edges.yes,edges.no⟩,tail)

def parse (ts : Tokens) : Option (Ordered × Tokens) := do
  let (count,lo,hi,rest) ← interval ts
  body count lo hi rest

end Ordered
end Vive.C.Views
