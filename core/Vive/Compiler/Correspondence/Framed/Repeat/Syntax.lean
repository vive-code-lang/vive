-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Framed.Names

/-! The source names of a repetition and their lexical bindings
    precede the expansion into a private worker call. -/
namespace Vive.Compiler.Correspondence.Framed.Repeat

structure Plan where
  site : Surface.Site
  op : Operation
  scope : Names
  dest : String
  count : String
  seed : String
  given : op.operands = [dest,count,seed]
  first : String

def Plan.operands (p : Plan) := [p.scope.argument p.dest,p.scope.argument p.count,p.scope.argument p.seed]

end Vive.Compiler.Correspondence.Framed.Repeat
