-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser

/-! Read a direct octet access and both continuations from a tokenized
    C worker. A successful guard uses the same operands as the transfer. -/
namespace Vive.C.Views
open Scalar (Place Expr Tokens)

namespace Transfer

inductive Action where
  | load (dst : Place)
  | store (value : Expr)
  deriving Repr, DecidableEq

structure Operands where
  view : Place
  index : Expr
  action : Action
  deriving Repr, DecidableEq

inductive Bounds where
  | omitted
  | checked
  | preflight (name : String)
  deriving Repr, DecidableEq

structure Checks where
  bounds : Bounds
  size : Bool
  deriving Repr, DecidableEq

end Transfer

structure Transfer extends Transfer.Operands where
  checks : Transfer.Checks
  success : String
  failure : Option String
  deriving Repr, DecidableEq

namespace Transfer
open Scalar.Parser (expression object jump)

/-- The complete optional conditional jump before the assignment. -/
def preamble : Tokens → Option (Option (Expr × String) × Tokens)
  | .name "if" :: .symbol "(" :: tail => do
    let (.unary .logicalNot test, .symbol ")" :: tail) ← expression {} tail | none
    let (failure,rest) ← jump tail
    return (some (test,failure),rest)
  | ts => some (none,ts)

/-- Read the entire assignment and distinguish its destination from
    the descriptor of the byte range. -/
def operands (ts : Tokens) : Option (Operands × Tokens) := do
  let (.outer dst,rest) ← object {} ts | none
  match dst,rest with
  | target, .symbol "=" :: ts =>
    let (.outer (.field view "data"), .symbol "[" :: ts) ← object {} ts | none
    let (idx, .symbol "]" :: .symbol ";" :: rest) ← expression {} ts | none
    return (⟨view,idx,.load target⟩,rest)
  | .field view "data", .symbol "[" :: ts =>
    let (idx, .symbol "]" :: .symbol "=" :: ts) ← expression {} ts | none
    let (.cast (.fixed ⟨false,.u8⟩) val, .symbol ";" :: rest) ← expression {} ts | none
    return (⟨view,idx,.store val⟩,rest)
  | _,_ => none

def Operands.room (op : Operands) : Expr :=
  .binary .lt op.index (.load (.outer (.field op.view "len")))

def Operands.fits (op : Operands) : Option Expr :=
  match op.action with
  | .load _ => none
  | .store val => some (.binary .le val (.literal .int 255))

def extent (op : Operands) (test : Expr) : Option Bounds :=
  if test = op.room then some .checked
  else match test with
    | .orElse (.load (.outer (.name flag))) room => if room = op.room then some (.preflight flag) else none
    | _ => none

/-- Match the scalar expression AST against the descriptor, index
    and stored value of the parsed assignment. -/
def conditions (op : Operands) : Option Expr → Option Checks
  | none => some ⟨.omitted,false⟩
  | some (.andAlso room size) =>
    if op.fits = some size then (extent op room).map (⟨·,true⟩) else none
  | some test =>
    if op.fits = some test then some ⟨.omitted,true⟩ else (extent op test).map (⟨·,false⟩)

/-- Give a worker its exact guard and the transfer checked against that guard. -/
def parseWith (make : Option Expr → Transfer → α) (ts : Tokens) : Option (α × Tokens) := do
  let (guard,ts) ← preamble ts
  let (op,ts) ← operands ts
  let (success,rest) ← jump ts
  let test := guard.map Prod.fst
  let checks ← conditions op test
  return (make test ⟨op,checks,success,guard.map Prod.snd⟩,rest)

def parse (ts : Tokens) : Option (Transfer × Tokens) :=
  parseWith (fun _ t => t) ts

/-- Read a complete transfer without any trailing statement. -/
def read (text : String) : Option Transfer := do
  let (transfer,[]) ← parse (← Scalar.Lexer.tokenize text) | none
  return transfer

end Transfer
end Vive.C.Views
