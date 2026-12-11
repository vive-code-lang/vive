-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Layout

namespace Vive.Surface.Driver
open Lean

/-- Read the active value from a checked export's word lanes. A sibling
    follows the whole layout, including any unused outcome payload lanes. -/
partial def observeValue (types : TypeEnv) (ty : Ty) (words : Array Int)
    (offset : Nat := 0) : Except String Json := do
  let read := fun (f : Layout.Field) => observeValue types f.type words (offset + f.offset)
  if types.isRecord ty then
    let fields ← (Layout.recordFields types ty).mapM fun f => do return (f.name, ← read f)
    return json fields.toList
  if types.isOutcome ty then
    let tag := words[offset]!.toNat
    let some arm := (Layout.arms types ty)[tag]? | throw s!"invalid {ty.spelling} tag from Core"
    return json [("tag",toJson arm.tag),("payload",.arr (← arm.fields.mapM read))]
  observeWord types ty words[offset]!.toNat

end Vive.Surface.Driver
