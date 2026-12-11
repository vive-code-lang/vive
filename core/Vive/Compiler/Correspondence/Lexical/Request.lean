-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Shape
import Vive.Core.ByteLayout
import Vive.Compiler.Correspondence.Lexical.Hosted.Signature

/-! An activation requests a named procedure or an operation on a
    borrowed binding. Each loan names its source binding. A window's
    endpoints occupy two ordered words among the evaluated operands. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Loan where
  name : String
  window : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive Access where
  | length
  | element
  | packed (layout : Core.ByteLayout)
  | store
  | within (op : Access)
  deriving Repr, DecidableEq, Inhabited

def Access.fromLayout (l : Core.ByteLayout) : Access := if l = .u8 then .element else .packed l

def Access.editing : Access → Bool
  | .store => true
  | .within op => op.editing
  | _ => false

inductive Request where
  | procedure (name : String) (loans : List Loan)
  | access (name : String) (kind : Access)
  | launch (group observation : String)
  | foreign (target : HostFrame)
  deriving Repr, DecidableEq, Inhabited

instance : Coe String Request := ⟨fun n => .procedure n []⟩

def Request.name : Request → String
  | .procedure key _ => key
  | .access key _ => key
  | .launch _ name => name
  | .foreign key => key.symbol

instance : ToString Request where
  toString
    | .procedure key _ => key
    | .foreign key => key.symbol
    | .launch group name => s!"spawn {group}.{name}"
    | .access key kind => s!"{key}.{repr kind}"

/-- The closed word interpretation supplies ordinary call replies. -/
def Request.localKey (resolve : String → Option String) : Request → Option String
  | .procedure key [] => resolve key
  | _ => none

end Vive.Compiler.Correspondence.Lexical
