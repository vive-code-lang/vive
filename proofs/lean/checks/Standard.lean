-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Standard

open ViveProofs.Libraries.Standard

run_cmd
  let files ← load "../../surface/std" "../../core/std"
  let c ← IO.ofExcept (certify files)
  IO.println s!"Surface std: {c.functions.length} public operations across {files.length} modules"
