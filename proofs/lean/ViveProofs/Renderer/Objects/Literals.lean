-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Literals
import ViveProofs.Renderer.Objects.Run

namespace ViveProofs.Renderer.Objects.Literals
open Vive Core Reference Native.ObjectC.Machine
open Native.ObjectC.Machine.Literals (memory addresses regions)
open C.Objects.Machine (Bases Initialized)
open Reference.FrameOccupancy.Composition (Inputs)

/-- Replay the named worker with its parsed immutable data. No pointer
    alignment or numeric address is inferred for a C string literal. -/
def run (u : C.TranslationUnit) (name : String) (places : List Nat) (pool : Array (Array UInt8))
    (extra : Array ByteArray) (base : Bases) (args : Cells) (fuel : Nat) : C.Objects.Machine.Status :=
  match Initialized.find u name with
  | none => .undefined
  | some w => C.Objects.Machine.execute w.code base fuel (w.frame places pool extra args)

theorem worker {extra : Array ByteArray} (im : Native.ObjectC.Machine.Literals.Image p root sym u)
    (typed : Core.Typing.WellTyped p root notes) (input : Inputs p.records im.proc.decl s)
    (values : InitialCells im.proc.decl.args.length (scope im.proc p.records im.worker.code)
      base (memory p.byteData extra) s c) (fuel : Nat) :
    Outcome p im.proc policy im.worker.code (addresses p.byteData base)
      (fun k => Reference.Machine.exec p policy (fuel+k) (Reference.Machine.frame im.proc s) [] (memory p.byteData extra))
      (run u sym (regions im.proc) p.byteData extra base c fuel) := by
  simp only [run,im.parsed,Initialized.frame,im.label]
  rw [C.Objects.Machine.relative_run im.relative base (addresses p.byteData base)]
  exact simulate im.code typed (dispatch im.named im.code) (.enter typed (.enter im.named) input) .entry
    (im.entry.entry values) fuel

end ViveProofs.Renderer.Objects.Literals
