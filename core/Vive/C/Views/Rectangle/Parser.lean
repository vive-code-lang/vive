-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Syntax
import Vive.C.Views.Affine.Parser

/-! Read both specific loop orders, clipping expressions, point
    actions, final cursor assignments and outgoing destinations.
    Read the row/column extents from the actual header. -/
namespace Vive.C.Views.Rectangle.Parser
open Scalar (Tokens)
open Scalar.Header (consume)

private def name : Tokens → Option (String × Tokens)
  | .name n :: ts => some (n,ts)
  | _ => none

private def constant (ts : Tokens) : Option (UInt64 × Tokens) := do
  let .number n :: .symbol ")" :: rest ← consume "UINT64_C(" ts | none
  guard (0<n ∧ n < UInt64.size)
  return (n.toUInt64,rest)

private def pair (ts : Tokens) : Option ((String × String) × Tokens) := do
  let (src,ts) ← name (← consume " && !vv_byte_ranges_overlap(" ts)
  let (dst,ts) ← name (← consume (".data," ++ src ++ ".len,") ts)
  return ((src,dst),← consume (".data,"++dst++".len)") ts)

private def span (ts : Tokens) : Option (Port × Tokens) := do
  let (v,ts) ← name (← consume "&&" ts)
  let length := "("++v++".len - UINT64_C(1))"
  let (dx,ts) ← constant (← consume (".len >= UINT64_C(1) && (aff_rows - UINT64_C(1)) <= "++length++" /") ts)
  let (dy,ts) ← constant (← consume ("&& (aff_columns - UINT64_C(1)) <= ("++length++" - (aff_rows - UINT64_C(1)) * UINT64_C("++toString dx++")) /") ts)
  return (⟨.name v,dx,dy⟩,ts)

private def tile (axis count : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let start := axis++"_start"
  let stop := axis++"_stop"
  let pre := "for (uint64_t "++start++" = 0,"++stop++"; "++start++" < "++count++"; "++start++" = "++stop++") {"
  let .number k :: tail ← consume (pre ++ stop++" = "++count++" - "++start++" < ") ts | none
  guard (0<k ∧ k<2^31)
  return (k,← consume ("? "++count++" : "++start++" + "++toString k++";") tail)

private def loop (which start stop : String) : Tokens → Option Tokens :=
  consume ("for (uint64_t "++which++" = "++start++"; "++which++" < "++stop++"; ++"++which++") {")

private def schedule (ts : Tokens) : Option (Order × Tokens) := do
  let r := "aff_row"
  let c := "aff_column"
  if let some rest := loop c "0" "aff_columns" ts then return (.column,← loop r "0" "aff_rows" rest)
  let (h,ts) ← tile r "aff_rows" ts
  let (w,ts) ← tile c "aff_columns" ts
  let ts ← loop r "aff_row_start" "aff_row_stop" ts
  return (.tiled h w,← loop c "aff_column_start" "aff_column_stop" ts)

private def writes : Affine.Action → Bool
  | .byte _ t => (t.action matches .store ..)
  | _ => false

private def capped (ts : Tokens) : Option (Option UInt64 × Tokens) :=
  match consume "&& aff_rows <=" ts with
  | none => some (none,ts)
  | some tail => do let (v,rest) ← constant tail; return (some v,rest)

private def ports (ts : Tokens) : Option (Port × Option Port × Tokens) :=
  match pair ts with
  | none => do
    let (p,rest) ← span ts
    return (p,none,rest)
  | some ((a,b),tail) => do
    let (p,rest) ← span tail
    let (q,more) ← span rest
    guard (p.view = .name a ∧ q.view = .name b)
    return (p,some q,more)

private structure Header where
  rows : String
  cols : String
  outer : String
  cap : Option UInt64

private def header (ts : Tokens) : Option (Header × Tokens) := do
  let (rows,ts) ← name (← consume "{ const uint64_t aff_rows =" ts)
  let (cols,ts) ← name (← consume ", aff_columns =" ts)
  let (outer,ts) ← name (← consume "; if (" ts)
  let ts ← consume "== UINT64_C(0) && aff_rows > UINT64_C(0)" ts
  let (cap,ts) ← capped ts
  return (⟨rows,cols,outer,cap⟩,← consume "&& aff_columns > UINT64_C(0)" ts)

private def first (outer : String) (ts : Tokens) : Option (String × Tokens) := do
  let (.assign (.name inner) e,ts) ← Affine.Parser.action (← consume (outer++" = aff_row;") ts) | none
  guard (e = Counted.constant 0)
  return (inner,← consume (inner++" = aff_column;") ts)

private def finish (order : Order) (outer inner : String) (ts : Tokens) : Option (String × String × Tokens) := do
  let ts ← consume (if order = .column then "}" else "} } }") ts
  let (exit,ts) ← Scalar.Parser.jump (← consume (outer++" = aff_rows; "++inner++" = aff_columns;") ts)
  let ts ← consume "} }" ts
  let .name fallback :: .symbol ":" :: _ := ts | none
  return (exit,fallback,ts)

def parse (ts : Tokens) : Option (Plan × Tokens) := do
  let (h,ts) ← header ts
  let (src,dst,ts) ← ports ts
  let (order,ts) ← schedule (← consume ") {" ts)
  let (inner,ts) ← first h.outer ts
  let (body,ts) ← Affine.Parser.actions ts.length ts
  let (exit,fallback,ts) ← finish order h.outer inner ts
  let (a,b) := if dst.isNone && body.any writes then (none,some src) else (some src,dst)
  return (⟨order,.name h.outer,.name inner,.name h.rows,.name h.cols,h.cap,a,b,body,exit,fallback⟩,ts)

end Vive.C.Views.Rectangle.Parser
