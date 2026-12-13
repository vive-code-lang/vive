-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.LiteralRow
import ViveProofs.Parser.Family.Collection.Origin

/-! A staged literal keeps the source site of its declaring fragment. -/
namespace ViveProofs.Parser.Family.Assembly
open Vive.Surface.Frame (DeclarationFamily)

theorem literal_row (d : DeclarationFamily) :
    d.expandLiteral i env pad keys indent = result ↔
      LiteralOutcome d.file (Collection.site d i keys) d.body[i]! indent env pad result :=
  literal_iff

end ViveProofs.Parser.Family.Assembly
