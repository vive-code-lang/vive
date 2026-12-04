-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Views.Worker.Calls
import Vive.C.Scalar.Header.Tokens

/-! One affine column traversal captures the count before testing
    the initial cursor and each guarded access span. The point
    actions retain their actual failure destinations. -/
namespace Vive.C.Views.Affine
open Scalar (Place Expr)

inductive Limit where
  | number (n : UInt64)
  | slot (v : Place)
  deriving DecidableEq, Repr

def Limit.term : Limit → Expr
  | .number n => Counted.constant n
  | .slot v => Counted.operand v

structure Extent where
  view : Place
  minimum : UInt64
  deriving DecidableEq, Repr

structure Span extends Extent where
  base : Option Place
  step : UInt64
  divisor : UInt64
  deriving DecidableEq, Repr

inductive Term where
  | minimum (x : Extent)
  | base (x : Extent) (origin : Place)
  | travel (x : Span)
  deriving DecidableEq, Repr

structure Guard where
  cursor : Place
  count : Limit
  positive : Bool
  spans : List Term
  deriving DecidableEq, Repr

inductive Action where
  | assign (dst : Place) (expr : Expr)
  | byte (check : Option Expr) (access : Transfer)
  | packed (op : Packed)
  | call (site : Call.Site)
  deriving DecidableEq, Repr

def Action.targets : Action → List String
  | .assign .. => []
  | .byte _ t => t.failure.toList
  | .packed t => (t.refusal.map Prod.snd).toList
  | .call site => [site.no,site.refusal]

structure Loop extends Guard where
  body : List Action
  exit : String
  fallback : String
  deriving DecidableEq, Repr

end Vive.C.Views.Affine
