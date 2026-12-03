-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Clock
import Vive.Core.Native.ScalarC.Words

/-! At the for condition, the private lap comparison replaces the
    original comparison. The true edge enters an active iteration. -/
namespace Vive.C.Scalar.Ordered
open Core.Native.ScalarC.Workers (compare)

def readWord (p : Place) := Expr.load (.outer p)
def Clock.test (c : Clock) := compare .lt (readWord c.lap) (readWord c.laps)
def Clock.original (c : Clock) := compare c.cmp (readWord c.index) c.limit
def jumpIf (e : Expr) (yes no : String) : Fragment := ⟨[],[.branch e yes],no⟩

private def taken (f : Fragment) := match f.body with
  | [.branch _ yes] => yes
  | _ => ""

def restoreTest (m : Option Mark) (f : Fragment) : Fragment :=
  match m with
  | some ⟨c,.test⟩ =>
    if f = jumpIf c.test (taken f) f.next then jumpIf c.original (taken f) f.next else f
  | _ => f

def Entered (code : Block) (label : String) (before after_ : Option Mark) :=
  match code,after_ with
  | .transfer f,some ⟨c,.body⟩ =>
    before = c.mark .test ∧ f = jumpIf c.test label f.next ∧ label ≠ f.next
  | _,_ => False

instance {label : String} : Decidable (Entered code label prev next) := by unfold Entered; split <;> infer_instance
abbrev Carries (a : Address) (code : Block) (label : String) (before after_ : Option Mark) :=
  Keeps a code before after_ ∨ Entered code label before after_

end Vive.C.Scalar.Ordered
