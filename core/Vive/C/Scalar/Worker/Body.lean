-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Invocation

/-!
# Scalar C workers

The function returns a bool. Integer parameters are passed by value or
by restricted pointer. Uninitialized local declarations precede the
entry jump. Every labeled block ends with a jump or return. One step
executes a complete C block, including any nested automatic storage.
-/

namespace Vive.C.Scalar

inductive Block where
  | call (site : Invocation)
  | transfer (fragment : Fragment)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

/-- A parsed worker whose labels carry blocks in the selected statement grammar. -/
structure Worker (B : Type := Block) (V : Type := Variable) where
  name : String
  params : List V
  locals : List V
  entry : String
  blocks : List (String × B)
  helpers : List WordHelper.Key := []
  deriving DecidableEq, Repr

def Worker.vars (w : Worker B V) := w.params ++ w.locals
def Worker.fetch (w : Worker B V) (label : String) := w.blocks.lookup label

/-- Each live automatic object in a call gets a distinct cell. -/
def Worker.address (w : Worker B) : Address := (w.vars.map Variable.place).idxOf
def Worker.storage (w : Worker B) (xs : List Int) : Store :=
  fun i => (w.vars[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩

inductive Status where
  | running (state : Exit)
  | returned (ok : Bool) (store : Store)
  | undefined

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
