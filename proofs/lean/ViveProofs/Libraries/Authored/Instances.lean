-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Selection
import Vive.Compiler.Correspondence.Instance

/-! Resolve the library request with its original admission. Interpret
each chosen worker in that library, excluding the synthetic forwarding
client. Both alignment certificates cover the actual selected graph. -/
namespace ViveProofs.Libraries.Authored.Instances
open Vive.Core Vive.Compiler.Correspondence

variable {lib : Inventory files} {q : Query lib}

abbrev Certificate (s : Selected q) := Selection.Instance.Certificate lib.checked s.graph s.names q.request s.proc

def certify (s : Selected q) : Result (Certificate s) := do
  let client := q.physical s.scope.program
  let keep := fun symbol => q.direct || symbol != client
  let model ← Selection.interpret (Selection.standalone lib.checked) lib.checked s.graph s.names s.proc.decl.name client keep
  Selection.Instance.certify q.request s.lookup model

end ViveProofs.Libraries.Authored.Instances
