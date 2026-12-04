-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.WholeSyntax
import Vive.C.Views.Relocate.Frozen
import Vive.C.Views.Relocate.Program

/-! Read the final input byte before the memmove and publish both
    cursors and the exhausted count after it. -/
namespace Vive.C.Views.Relocate

def Whole.publish (t : Whole) (j : Job) (value : UInt8) (vars : Vars) (s : Slots) := do
  let s ← putWord vars s t.sample value.toUInt64
  let s ← putWord vars s t.read (j.pos j.src j.laps.toNat)
  let s ← putWord vars s t.write (j.pos j.dst j.laps.toNat)
  putWord vars s t.laps 0

def Whole.finish (t : Whole) (j : Job) (w : Worker) (s : Slots) (m : Heap) : Option Frame := do
  let last ← j.view.load? m j.last
  let out ← j.snapshot m j.laps.toNat
  let s ← t.publish j last w.vars s
  return ⟨t.exit,s,out.heap⟩

end Vive.C.Views.Relocate
