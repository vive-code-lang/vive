-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Conv.Delta

namespace ViveProofs.CoreSyntax.StorageOp

/-- Expose the outer matcher without depending on its generated name. -/
scoped elab "unfold_head" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  Lean.Elab.Tactic.Conv.changeLhs (← Lean.Meta.deltaExpand lhs (fun name => lhs.getAppFn.isConstOf name))

end ViveProofs.CoreSyntax.StorageOp
