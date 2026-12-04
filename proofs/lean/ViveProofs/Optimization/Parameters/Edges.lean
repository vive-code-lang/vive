-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

instance : LawfulBEq Exit where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

instance : LawfulBEq Edge where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all! [BEq.beq,instBEqEdge]
    exact eq_of_beq h.2
  rfl := by
    intro a
    cases a <;> simp! [BEq.beq,instBEqEdge]
    exact beq_self_eq_true _


abbrev Row := Edge × SSA.Value

end ViveProofs.Optimization.Parameters
