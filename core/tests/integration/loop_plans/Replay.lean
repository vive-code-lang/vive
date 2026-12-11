-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import tests.integration.checked_optimizer.OrderedMaps
import tests.integration.loop_plans.MotionRows
import tests.integration.loop_plans.Reference
import tests.integration.loop_plans.AffineExits
import tests.integration.loop_plans.CallAccess
import tests.integration.loop_storage
import tests.integration.loop_affine.Plans

/-! Native replay of the selected optimizer test. Each client owns its expectations. -/
def main : List String → IO Unit
  | ["maps", file] => LoopPlanCases.orderedMaps file
  | ["motion", file] => LoopPlanCases.motionRows file
  | ["reference", file] => LoopPlanCases.reference file
  | ["exits"] => LoopPlanCases.affineExits
  | ["calls"] => LoopPlanCases.calls
  | ["storage"] => LoopPlanCases.storage
  | ["affine", file] => LoopPlanCases.affine file
  | _ => throw (IO.userError "expected maps FILE, motion FILE, reference FILE, exits, calls, storage or affine FILE")
