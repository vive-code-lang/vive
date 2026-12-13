-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Relay
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Compiler.Correspondence.Framed.Names

/-! The written resident request precedes handler selection and
    storage adaptation. Forwarding fills a contiguous formal slice
    after the handler's first resident parameter. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall

structure Extra (range? : Option RangeScope) (written : List String) where
  fields : List String
  supplied : List String
  expansion : Forward id written (rangeFields range? fields) supplied

structure Plan where
  site : Surface.Site
  op : Operation
  handler : String
  target : String
  root : String
  pos : String
  written : List String
  terms : op.operands = handler :: root :: pos :: written
  extra : Extra op.range? written
  scope : Names
  key : String
  relay? : Option {r : Relay // r.written.toSite = site ∧ r.at root pos} := none

def Plan.owner (x : Plan) := x.scope.argument x.root
def Plan.index (x : Plan) := x.scope.argument x.pos
def Plan.state (x : Plan) := x.extra.supplied.map x.scope.argument
def Plan.request (x : Plan) := x.target :: x.owner :: x.index :: x.state

end Vive.Compiler.Correspondence.Framed.EditCall
