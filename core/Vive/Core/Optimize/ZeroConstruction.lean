-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

/-! Follow fully initialized scalar zeros into fixed arrays and products.
    A repeated element is worth folding even when its layout has padding. -/
namespace Vive.Core.ZeroConstruction

/-- Capacity zero creates only a descriptor. Even with a custom allocator
    the runtime neither visits a resident nor requests storage. -/
def emptyStore? : Op → Option Nat
  | .init dst (.lit 0) | .sinit dst (.lit 0) => some dst
  | _ => none

private inductive Zero where
  | simple | repeated
  deriving BEq

private def formed (known : Std.HashMap Nat Zero) : Op → Option (Nat × Zero)
  | .set i (.lit 0) | .scalar i (.boolSet false) | .scalar i (.fromBits _ (.lit 0))
  | .scalar i (.octetOfWord (.lit 0)) | .scalar i (.integer ⟨.set,_,_⟩ (.lit 0) _) =>
    some (i,.simple)
  | .move src dst => (known[src]?).map (dst, ·)
  | .object (.fill dst src _) => (known[src]?).map fun _ => (dst,.repeated)
  | .pack dst fields => do
    let mut shape := Zero.simple
    for i in fields do
      if (← known[i]?) == .repeated then shape := .repeated
    return (dst,shape)
  | _ => none

/-- Instructions that construct or allocate an all-zero aggregate containing a fill.
    Terms in an uninterrupted constructor sequence have no unknown writes.
    A new basic block, call or other operation ends the sequence. -/
def sites (p : CheckedProc) : Std.HashSet Nat := Id.run do
  unless p.code.any (· matches .step (.object (.fill ..)) ..) do return {}
  let mut known : Std.HashMap Nat Zero := {}
  let mut result := {}
  for pc in [:p.code.size] do
    if p.graph.heads[pc]! == pc then known := {}
    let .step op .. := p.code[pc]! | continue
    if let .cellNew _ item := op then
      if known[item]? == some Zero.repeated then result := result.insert pc
    match formed known op with
    | none => known := {}
    | some (dst,shape) =>
      known := known.insert dst shape
      -- A single-field wrapper just forwards the aggregate. Keep the
      -- fact for enclosing products without materializing another zero.
      if shape == .repeated && !(op matches .move .. | .pack _ [_]) then
        result := result.insert pc
  return result

end Vive.Core.ZeroConstruction
