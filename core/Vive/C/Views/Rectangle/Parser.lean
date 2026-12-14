-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Syntax
import Vive.C.Views.Affine.Parser

/-! Read both specific loop orders, clipping expressions, point
    actions, final cursor assignments and outgoing destinations.
    Read the row/column extents from the actual header. -/
namespace Vive.C.Views.Rectangle.Parser
open Read (after skip named)

private def constant : Read UInt64 := do
  let n ← Ordered.constant
  guard (0 < n)
  return n

private def pair : Read (String × String) := do
  let src ← after "&& !vv_byte_ranges_overlap(" named
  let dst ← after s!".data, {src}.len," named
  skip s!".data, {dst}.len)"
  return (src,dst)

private def span : Read Port := do
  let v ← after "&&" named
  let length := s!"({v}.len - UINT64_C(1))"
  let dx ← after s!".len >= UINT64_C(1) && (aff_rows - UINT64_C(1)) <= {length} /" constant
  let dy ← after s!"&& (aff_columns - UINT64_C(1)) <= ({length} - (aff_rows - UINT64_C(1)) * UINT64_C({dx})) /" constant
  return ⟨.name v,dx,dy⟩

private def tile (axis count : String) : Read Nat := do
  let start := axis ++ "_start"
  let stop := axis ++ "_stop"
  skip (s!"for (uint64_t {start} = 0, {stop}; {start} < {count}; {start} = {stop})" ++ " {")
  let k ← after s!"{stop} = {count} - {start} <" Read.number
  guard (0 < k ∧ k < 2^31)
  skip s!"? {count} : {start} + {k};"
  return k

private def loop (which start stop : String) : Read Unit :=
  skip (s!"for (uint64_t {which} = {start}; {which} < {stop}; ++{which})" ++ " {")

private def schedule : Read Order := do
  let r := "aff_row"
  let c := "aff_column"
  if (← optional (loop c "0" "aff_columns")).isSome then
    loop r "0" "aff_rows"
    return .column
  let h ← tile r "aff_rows"
  let w ← tile c "aff_columns"
  loop r "aff_row_start" "aff_row_stop"
  loop c "aff_column_start" "aff_column_stop"
  return .tiled h w

private def writes : Affine.Action → Bool
  | .byte _ t => (t.action matches .store ..)
  | _ => false

private def ports : Read (Port × Option Port) := do
  let both ← optional pair
  let src ← span
  let some (a,b) := both | return (src,none)
  let dst ← span
  guard (src.view == .name a && dst.view == .name b)
  return (src,some dst)

private def header : Read (String × String × String × Option UInt64) := do
  let rows ← after "{ const uint64_t aff_rows =" named
  let cols ← after ", aff_columns =" named
  let outer ← after "; if (" named
  skip "== UINT64_C(0) && aff_rows > UINT64_C(0)"
  let cap ← optional (after "&& aff_rows <=" constant)
  skip "&& aff_columns > UINT64_C(0)"
  return (rows,cols,outer,cap)

private def first (outer : String) : Read String := do
  let .assign (.name inner) e ← after s!"{outer} = aff_row;" Affine.Parser.action | failure
  guard (e == Counted.constant 0)
  skip s!"{inner} = aff_column;"
  return inner

private def finish (order : Order) (outer inner : String) : Read String := do
  if order == .column then skip "}" else skip "} } }"
  let exit ← Read.target s!"{outer} = aff_rows; {inner} = aff_columns;"
  skip "} }"
  return exit

def parse : Read Plan := do
  let (rows,cols,outer,cap) ← header
  let (src,dst) ← ports
  let order ← after ") {" schedule
  let inner ← first outer
  let body ← Affine.Parser.actions
  let exit ← finish order outer inner
  let (a,b) := if dst.isNone && body.any writes then (none,some src) else (some src,dst)
  return ⟨order,.name outer,.name inner,.name rows,.name cols,cap,a,b,body,exit,← Read.label⟩

end Vive.C.Views.Rectangle.Parser
