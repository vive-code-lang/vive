-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Formula

/-! Facts asserted at each C label. A memo records the expression
    currently represented by an initialized private word. -/
namespace Vive.C.Scalar.Motion

def Memo.cells (m : Memo) := m.key :: sources m.expr

structure Need where
  inputs : List Place := []
  saved : List Memo := []
  deriving DecidableEq

def Need.cells (n : Need) := n.inputs ++ n.saved.flatMap Memo.cells
def Need.add (n : Need) (m : Memo) := { n with saved := m :: n.saved }
abbrev Need.covers (n t : Need) := t.inputs ⊆ n.inputs ∧ t.saved ⊆ n.saved

abbrev CanAdd (keys : List Place) (a : Address) (n : Need) (m : Memo) :=
  m.key ∈ keys ∧
  (∀ p ∈ sources m.expr, p ∈ n.inputs ∨ p ∈ n.saved.map Memo.key) ∧
  ∀ p ∈ sources m.expr ++ n.cells, a m.key ≠ a p

end Vive.C.Scalar.Motion
