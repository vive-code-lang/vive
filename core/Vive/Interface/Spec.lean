-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Types

/-! Abstract outcomes and the settlement protocol used to check callers. -/

namespace Vive.Interface

inductive Outcomes (S : Type) where
  | only (value : Bool) (state : S)
  | both (yes no : S)

def Outcomes.after (o : Outcomes S) (b : Bool) : Option S :=
  match o with
  | .only v s => if v = b then some s else none
  | .both l r => some (if b then l else r)

structure Spec (S Op R : Type) where
  rule : S → Op → Option (Outcomes S)
  finish : S → R → Bool

namespace Settlement

def api : Spec Phase Action Outcome where
  rule
    | .fresh, .submit => some (.both .committed .uncertain)
    | .fresh, .abandon => some (.only true .abandoned)
    | .uncertain, .reconcile => some (.both .committed .fresh)
    | _, _ => none
  finish s r := decide ((s = .committed ∧ r = .applied) ∨ (s = .abandoned ∧ r = .unapplied))

end Settlement
end Vive.Interface
