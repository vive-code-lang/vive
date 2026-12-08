-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.RecordFields

/-- Paths use the same reversed field order as a place projection.
    The empty path denotes a view whose elements are arrays. -/
abbrev ArrayPaths := Std.HashSet (List Nat)
abbrev ArraySites := Std.HashMap Nat ArrayPaths

def shortCopy (n : Nat) (elem : ObjectShape) : Bool :=
  n ≤ 16 && elem.bytePlain && elem matches .scalar _

private def readPath? (g : SSA.Graph) (producer : Nat) : Option (Nat × List Nat) := do
  let (pc, path) ← match g.sites[producer]!.instruction with
    | .step (.scalar _ (.project owner ⟨false,path⟩)) .. => do
      let some (.result read _ true) := owner.input? | none
      pure (read,path)
    | _ => pure (producer,[])
  guard (g.sites[pc]!.instruction matches .step (.object (.read ..)) ..)
  return (pc,path)

/-- Follow the stored value through record construction to its input.
    Charge each scalar move equally regardless of its byte width. -/
private partial def selectArrays (g : SSA.Graph)
    (shape : ObjectShape) (value : SSA.Binding) (sites : ArraySites) : ArraySites := Id.run do
  let some (.result producer _ true) := value.input? | return sites
  match shape with
  | .product _ fields =>
    let .step (.pack _ values) .. := g.sites[producer]!.instruction | return sites
    let mut selected := sites
    for (field,input) in fields.zip values do
      selected := selectArrays g field input selected
    return selected
  | .array n elem =>
    if !shortCopy n elem then return sites
    let some (read,source) := readPath? g producer | return sites
    return sites.alter read fun paths => some ((paths.getD {}).insert source)
  | _ => return sites

/-- Which short arrays should be read elementwise to feed a typed store? -/
def transferReads (g : SSA.Graph) : ArraySites := Id.run do
  let mut sites := {}
  for h : pc in [:g.sites.size] do
    let .step (.object (.write _ _ value shape)) .. := g.sites[pc].instruction | continue
    sites := selectArrays g shape value sites
  return sites

end Vive.Core.RecordFields
