-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.RecordFields

private structure Cell where
  store : SSA.Value
  index : SSA.Value
  deriving BEq

private def cell? (store : SSA.Binding) (index : SSA.Word) : Option Cell := do
  return ⟨← store.input?, ← index.value?⟩

private def snapshot? (g : SSA.Graph) (first : Nat) (src : SSA.Binding) : Option Cell := do
  let .result read _ true ← src.input? | none
  guard (first ≤ read)
  let .step (.scalar _ (.project ptr ⟨true,[]⟩)) .. := g.sites[read]!.instruction | none
  let .result borrow _ true ← ptr.input? | none
  let .step (.borrowCell _ store idx) .. := g.sites[borrow]!.instruction | none
  cell? store idx

/-- A swap of the very same field is the identity on *both* outputs.
    Only follow copies in a straight-line block with no intervening memory
    effect. In particular, an indexed write or a call ends the snapshot. -/
def exchanges (p : CheckedProc) : Std.HashMap Nat (Std.HashSet Nat) := Id.run do
  let g := p.graph
  let slots := p.decl.slots.toArray
  let mut first := 0
  let mut origins : Std.HashMap SSA.Value (Cell × Nat) := {}
  let mut sites := {}
  for h : pc in [:g.sites.size] do
    if g.heads[pc]! == pc then
      first := pc
      origins := {}
    match g.sites[pc].instruction with
    | .step (.unpack src fields) .. =>
      if let some cell := snapshot? g first src then
        for (dst,i) in fields.zipIdx do
          if let some v := dst.output? true then origins := origins.insert v (cell,i)
      continue
    | .step (.exchange buf idx elem) .. =>
      if let some cell := cell? buf idx then
        if let some (.result packed _ true) := elem.input? then
          if let .step (.pack _ fields) .. := g.sites[packed]!.instruction then
            let mut same : Std.HashSet Nat := {}
            for (src,i) in fields.zipIdx do
              if src.input?.bind (origins[·]?) == some (cell,i) then same := same.insert i
            unless same.isEmpty do sites := sites.insert pc same
    | .step (.drop x) .. =>
      if slots[x.home]!.ty.isBorrowed then continue
    | .step op .. =>
      if op matches .pack .. | .move .. | .clear .. | .set .. | .scalar .. | .bin .. | .select .. then continue
    | _ => pure ()
    first := pc + 1
    origins := {}
  return sites
end Vive.Core.RecordFields
