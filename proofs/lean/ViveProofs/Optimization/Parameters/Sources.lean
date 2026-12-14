-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Rename
import Vive.Core.SSA.Joins

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

theorem built (given : Parameter.Built p) : Complete p := by
  induction given with
  | fresh => exact covered _
  | renamed _ ih => exact ih.rename _

theorem arity (given : Parameter.Built p) : p.arity = p.edges.length := by
  induction given with
  | fresh key rows =>
    obtain ⟨_,size,keys⟩ := shape key (rows.map Prod.fst) rows.length rows
    simp [size,keys]
  | renamed _ ih => exact ih

end ViveProofs.Optimization.Parameters
