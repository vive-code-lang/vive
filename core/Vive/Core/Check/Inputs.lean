-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteMap
import Vive.Core.SourceScope
import Vive.Core.ValueInputs

/-! Expand input and result bindings before admission checks bodies.
    Rechecking a concrete image preserves its private copies and homes. -/
namespace Vive.Core.Admission

/-- A source cannot supply child windows or field homes. The checker
    allocates them during lowering, including for programmatic input. -/
abbrev initialFrame (rechecking : Bool) (source : Proc) : Proc :=
  if rechecking then source else {source with
    childWindows := [], stagedResults := []
    args := source.args.map fun s => {s with placeHome := none}
    locals := source.locals.map fun s => {s with placeHome := none}}

/-- A byte map uses its canonical loop. Ordinary declarations expand
    staged results and private copies of value inputs. -/
def expandInput (rechecking : Bool) (source : Proc) : Result Proc :=
  let d := initialFrame rechecking source
  match d.byteMap with
  | some spec =>
    if d.floatFamily then pure d
    else pure { (spec.elaborate d.name d.origin d.location d.isPrivate) with sourceName := d.sourceName }
  | none => Check.atSource d.location (if rechecking then ValueInputs.recheck d else ValueInputs.expand d)

end Vive.Core.Admission
