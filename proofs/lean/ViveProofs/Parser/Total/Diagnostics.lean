-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total
import ViveProofs.Parser.Total.Result

/-! A failed expression read returns a located syntax diagnostic. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open scoped Pass.Recursion

theorem expression_diagnostic (input : Input s) (floor : 0 < m)
    (read : Pass.finish (expression m) s = .error msg) : Diagnostic s.path msg :=
  (results input m floor).failure read

end ViveProofs.Parser.Total
