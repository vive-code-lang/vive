-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Locations
import Vive.C.Objects.Managed.Symbolic.Bounds

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

open Storage (Term Value)
open Storage.Observations (ValueAt)

def test (cut : Nat) (f : Frame) (w : World) : Term → Option Bool
  | .binary op (.literal n) src => do
    let _ ← originalSlot f w src
    limit cut true op n
  | .binary op src (.literal n) => do
    let _ ← originalSlot f w src
    limit cut false op n
  | .unary .logicalNot x => (test cut f w x).map Bool.not
  | _ => none

theorem boolTruth (b : Bool) : (Value.bool b).truth = some b := by cases b <;> rfl

theorem condition {t : Term} (band : Above k e) (ok : test k f w t = some b) :
    ValueAt (context allow f) (fill e w) t (.bool b) := by
  induction t using test.induct generalizing b with
  | case1 op n src =>
    rw [test] at ok
    obtain ⟨i,got,cmp⟩ := Option.bind_eq_some.mp ok
    exact Storage.Observations.expression (Storage.Observations.literal n) (parameter_read got) (right cmp (band i))
  | case2 op src n h =>
    rw [test] at ok <;> try assumption
    obtain ⟨i,got,cmp⟩ := Option.bind_eq_some.mp ok
    exact Storage.Observations.expression (parameter_read got) (Storage.Observations.literal n) (left cmp (band i))
  | case3 x ih =>
    rw [test] at ok
    obtain ⟨v,go,rfl⟩ := Option.map_eq_some'.mp ok
    exact Storage.Observations.negate (ih go) (boolTruth v)
  | case4 => simp [test] at ok

end Vive.C.Objects.Managed.Symbolic
