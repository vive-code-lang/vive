-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import AuditProject

open Lean Elab Command

run_cmd IO.println (← auditProject).compress
