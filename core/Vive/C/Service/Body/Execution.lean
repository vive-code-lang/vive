-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Requests
import Vive.C.Service.Body.Bytes
import Vive.C.Service.Body.Calls
import Vive.C.Service.Body.Driver
import Vive.C.Service.Body.Objects.Run

/-! One transition executes an entire C label on the active thread.
The caller receives the updated public frame once the last activation
returns. A wait has no further productive step on a solitary thread. -/
namespace Vive.C.Service.Body
open Runtime.Service (RunOptions)

def transfer (defs : Definitions) (a : Active) : Last → Effect (Option Status)
  | .ret code => .fixed (some (ret a code))
  | .structured b => Objects.run a b
  | .floating f => .fixed (floating a f)
  | .raw f => .fixed (fragment a f)
  | .invoke c => .fixed (invoke defs a c)
  | .test op y n => react a y n op
  | .allocate i dst x how y n => allocation a i dst x how y n
  | .fork _ => .fixed none
  | .copy op y n => .fixed (op.run a y n)
  | .bytes op => .fixed (op.run a)
  | .access op => .fixed (access a op)

def step (defs : Definitions) (a : Active) : Effect (Option Status) :=
  match a.toThread.fetch with
  | none => .fixed none
  | some b =>
    match b.before.foldlM Prefix.run a with
    | none => .fixed none
    | some next => transfer defs next b.last

def serial (defs : Definitions) : Driver Status where
  start input := (defs.start input).map Status.active
  next _ state :=
    match state with
    | .active s => some (step defs s)
    | _ => none
  result n state :=
    match state with
    | .returned code _ world => some (world.output n code)
    | _ => none
  terminal := by intro _ x; cases x <;> simp

end Vive.C.Service.Body
