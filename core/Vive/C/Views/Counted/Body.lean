-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Reader
import Vive.C.Views.Packed.Memory
import Vive.C.Views.Worker.Variables

/-! The scalar and byte statements in a counted C loop. They use
    the same operand and transfer readers as ordinary worker blocks. -/
namespace Vive.C.Views.Counted
open Scalar (Tokens Place Expr)

inductive Statement where
  | jump (label : String)
  | assign (dst : Place) (val : Expr) (next : String)
  | branch (cond_ : Expr) (yes no : String)
  | byte (check : Option Expr) (op : Transfer)
  | packed (op : Packed)
  deriving DecidableEq, Repr

def Statement.labels (name : String → String) : Statement → Statement
  | .jump l => .jump (name l)
  | .assign p x l => .assign p x (name l)
  | .branch c y n => .branch c (name y) (name n)
  | .byte cond_ t => .byte cond_ {t with success := name t.success,failure := t.failure.map name}
  | .packed t => .packed {t with success := name t.success,refusal := t.refusal.map fun (c,l) => (c,name l)}

def Statement.scalar : Scalar.Fragment → Option Statement
  | ⟨[],[],l⟩ => some (.jump l)
  | ⟨[],[.assign (.outer dst) e],l⟩ => some (.assign dst e l)
  | ⟨[],[.branch cond_ y],n⟩ => some (.branch cond_ y n)
  | _ => none

def Statement.bytes (ts : Tokens) : Option (Statement × Tokens) := do
  if let some (p,tail) := Packed.parse ts then return (.packed p,tail)
  Transfer.parseWith Statement.byte ts

def Statement.parse (ts : Tokens) : Option (Statement × Tokens) := do
  if let some (b,rest) := Statement.bytes ts then return (b,rest)
  let (f,rest) ← Scalar.Parser.fragment ts
  return (← Statement.scalar f,rest)

/-- Inspect the following labeled branch without consuming it.
    The worker reads and checks the original scalar body separately. -/
def fallback : Read (String × Expr × String × String) := do
  let l ← Read.label
  let some (.branch c yes no,_) := Statement.parse ((← get).drop 2) | failure
  return (l,c,yes,no)

end Vive.C.Views.Counted
