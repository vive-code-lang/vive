-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Relay
import Vive.Compiler.Correspondence.Framed.Places
import Vive.Compiler.Correspondence.Framed.Names

/-! The written resident request precedes handler selection and
    storage adaptation. Forwarding fills a contiguous formal slice
    after the handler's first resident parameter. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall

/-- Keep the declaration names for checking the selected worker. Only
    omitted defaulted positions override a fragment's name bindings. -/
def operands (range? : Option RangeScope) (fields : List String) (defaults : Std.HashMap String String) :=
  let names := rangeFields range? fields
  if defaults.isEmpty then names else fields.zipWith defaults.getD names

def places (words : List String) := words.filter (!Vive.Source.hasMarker · '@')

structure Extra (range? : Option RangeScope) (written : List String) where
  positions : List (String × List String)
  defaults : Std.HashMap String String
  supplied : List String
  values : List String
  expansion : Forward id (places written) (operands range? (positions.map Prod.fst) defaults) supplied
  inferred : List String

/-- Recover the formal labels covered by both supplied ends and the gap. -/
def Extra.fields (e : Extra range? written) :=
  e.positions.flatMap fun (name,cols) => if cols.isEmpty then [name] else cols

structure Plan where
  site : Surface.Site
  op : Operation
  handler : String
  binding : String
  root : String
  pos : String
  written : List String
  terms : op.operands = handler :: root :: pos :: written
  extra : Extra op.range? written
  scope : Names
  key : String
  relay? : Option {r : Relay // r.written.toSite = site ∧ r.at root pos} := none
  local? : Option Surface.Frame.LocalCall := none

def Plan.target (x : Plan) := x.local?.elim x.binding (·.target)
def Plan.owner (x : Plan) := x.scope.argument x.root
def Plan.index (x : Plan) := x.scope.argument x.pos
def Plan.state (x : Plan) :=
  let state := x.extra.values.map x.scope.argument
  let captured := x.local?.elim state fun fn => state ++ fn.actuals.map Prod.fst
  captured ++ x.written.filter (Vive.Source.hasMarker · '@')
def Plan.symbol (x : Plan) := Surface.Frame.Callable.completeTarget x.extra.inferred x.target
def Plan.request (x : Plan) := x.symbol :: x.owner :: x.index :: x.state

end Vive.Compiler.Correspondence.Framed.EditCall
