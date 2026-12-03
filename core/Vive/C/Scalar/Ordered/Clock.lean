-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Guard
import Vive.C.Scalar.Motion.Linear
import Vive.C.Scalar.Peeling.Writes

/-! The private lap variables and the source induction variable.
    A mark records the phase at a control point. A source update
    advances the index in the body before the for increment. -/
namespace Vive.C.Scalar.Ordered
open Core.IR (Cmp)

structure Clock where
  lap : Place
  laps : Place
  index : Place
  limit : Expr
  inclusive : Bool
  stride : UInt64
  deriving DecidableEq, Repr

abbrev Clock.cmp (c : Clock) := Forward.cmp c.inclusive

inductive Phase where
  | test
  | body
  | advanced
  deriving DecidableEq, Repr

structure Mark where
  clock : Clock
  phase : Phase
  deriving DecidableEq, Repr

def Clock.mark (c : Clock) (phase : Phase) := some (Mark.mk c phase)

def Clock.fixed (c : Clock) := c.laps :: Motion.sources c.limit
def Clock.reads (c : Clock) := c.lap :: c.fixed
def Clock.cells (c : Clock) := c.index :: c.reads

def update? : Block → Option Action
  | .transfer ⟨[],[op],_⟩ => some op
  | _ => none

abbrev Stable (a : Address) (code : Block) (xs : List Place) :=
  ∀ p ∈ xs, Peeling.Stable a (a p) code

def Keeps (a : Address) (code : Block) (before : Option Mark) : Option Mark → Prop
  | none => True
  | some m => (before = some m ∧ Stable a code m.clock.cells) ∨
      (m.phase = .advanced ∧ before = m.clock.mark .body ∧
        update? code = some (Motion.bump m.clock.index m.clock.stride) ∧ Stable a code m.clock.reads)

instance : Decidable (Keeps a code prev next) := by cases next <;> unfold Keeps <;> infer_instance

end Vive.C.Scalar.Ordered
