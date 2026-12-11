-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lanes
import Vive.Surface.Frame.Origins
import Vive.Surface.Lowering.Emit

/-! Retain the checked declaration, lexical scope and physical layout
    used to interpret a Surface expression or value procedure. -/
namespace Vive.Compiler.Correspondence.Expression
open Core

structure Source where
  types : Surface.TypeEnv
  fn : Surface.CheckedFunction
  names : Std.HashMap String String
  frame? : Option Vive.Source.Signature := none
  wrapping : Bool := false
  templates : Std.HashMap String Surface.TemplateOrigin := {}
  layouts : Std.HashMap String Surface.ProcedureLayout := {}
  providers : Std.HashMap String Surface.Provider.CallPlan := {}
  operands : Surface.SiteMap (Array (Option Surface.Ownership.OperandTemp)) := {}
  resolve : String → Option String := some
  adapter? : Option Nat := none
  expansion : Option Surface.Frame.Expansion := none

/-- A brace expression records the resolved builtin at its site. A
    logical word frame uses its callable names to distinguish a local
    procedure from a primitive with the same spelling. -/
def Source.packed? (c : Source) (token : Surface.Token) : Option IR.LaneOp :=
  match (c.fn.exprs[token.toSite.key]?).bind (·.call) with
  | some .lanes => Surface.Lanes.parse? token
  | none => if c.frame?.isSome && !c.names.contains token.text then Surface.Lanes.parse? token else none
  | _ => none

end Vive.Compiler.Correspondence.Expression
