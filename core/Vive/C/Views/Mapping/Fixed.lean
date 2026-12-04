-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Clock
import Vive.C.Views.Mapping.Script

/-! Execute the counted scalar loop, retaining all original
    assignments and charging its comparisons and jumps. -/
namespace Vive.C.Views.Mapping.Fixed
open Scalar (Place)

def action (cmd : Action) (vars : Vars) (counter : Place) (slots : Slots) : Option Slots :=
  match cmd with
  | .jump => some slots
  | .set p e => compute vars slots p e
  | .increment => compute vars slots counter (Counted.bump counter)

def section_ (cmds : List Action) (vars : Vars) (counter : Place) (slots : Slots) : Timed Slots :=
  match cmds with
  | [] => ⟨0,some slots⟩
  | op::ops => match action op vars counter slots with
    | none => .invalid
    | some next => (section_ ops vars counter next).next

def Script.laps (c : Script) (vars : Vars) (s : Slots) : Nat → Timed Slots
  | 0 => ⟨1,some s⟩
  | n+1 => ((section_ c.body vars c.counter s).bind (fun slots => c.laps vars slots n)).next

def Script.apply (c : Script) (vars : Vars) (s : Slots) : Timed Slots :=
  match compute vars s c.counter (Counted.constant 0) with
  | none => .invalid
  | some next => (c.laps vars next c.limit.toNat).next

end Vive.C.Views.Mapping.Fixed
