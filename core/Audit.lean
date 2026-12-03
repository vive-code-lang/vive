-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveAudit

open Lean Elab Command

run_cmd
  let root := (System.FilePath.mk (← getFileName)).parent.getD "."
  let modules ← ViveAudit.coreModules root
  let report ← ViveAudit.inspect (← ViveAudit.load modules) .core
  logInfo m!"Audited {report.core.declarations} declarations across {modules.size} Core modules."
  logInfo m!"{report.core.theorems.size} public theorem declarations checked; axioms: {report.axioms}"
  logInfo m!"Replayed {report.replayed} declarations through the kernel."
