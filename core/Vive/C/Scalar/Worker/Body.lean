-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution

/-!
# Scalar C workers

The function returns a bool. Integer parameters are passed by value or
by restricted pointer. Uninitialized local declarations precede the
entry jump. Every labeled block ends with a jump or return. One step
executes a complete C block, including any nested automatic storage.
-/

namespace Vive.C.Scalar

def Worker.step (w : Worker) (addr : Address) (state : Exit) (helpers : Helpers := .specified) : Status :=
  match w.fetch state.label with
  | none | some (.call _) => .undefined
  | some (.ret ok) => .returned ok state.store
  | some (.transfer b) =>
    match b.exec addr state.store helpers with
    | none => .undefined
    | some out => .running out

def Worker.run (w : Worker) (addr : Address) (fuel : Nat) (state : Exit) (helpers : Helpers := .specified) : Status :=
  match fuel with
  | 0 => .running state
  | n+1 =>
    match w.step addr state helpers with
    | .running out => w.run addr n out helpers
    | other => other

end Vive.C.Scalar
