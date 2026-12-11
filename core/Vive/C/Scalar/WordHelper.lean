-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import Vive.C.Scalar.SignedShift

/-! Word helpers declared in the worker's translation unit. -/
namespace Vive.C.Scalar.WordHelper
open Core.IR (WordWidth LaneOp LaneWidth)

inductive Kind where
  | shift (w : WordWidth)
  | packed (op : LaneOp) (w : LaneWidth)
  deriving DecidableEq, Repr

def Kind.parse? (name : String) : Option Kind := do
  if let some w := SignedShift.width? name then return .shift w
  let (op,w) ← Packed.parse? name
  return .packed op w

def Kind.call : Kind → Expr → Expr → Expr
  | .shift w => SignedShift.call w
  | .packed op w => .wordLanes op w

abbrev Key := String × Kind

/-- Retain the full identifier, including the translation-unit prefix.
    Each distinct helper body only needs to be linked once per worker. -/
def candidate : Token → Tokens → Option Key
  | .name name, .symbol "(" :: _ => (Kind.parse? name).map (name,·)
  | _,_ => none

local instance : BEq Key := instBEqOfDecidableEq

def add (uses : List Key) : Option Key → List Key
  | none => uses
  | some id => if id ∈ uses then uses else id :: uses

def collect : Tokens → List Key → List Key
  | [],uses => uses
  | t :: rest,uses => collect rest (add uses (candidate t rest))

def body (ts : Tokens) := ts.dropWhile (· != .symbol "{")

def references (ts : Tokens) := collect (body ts) []

end Vive.C.Scalar.WordHelper
