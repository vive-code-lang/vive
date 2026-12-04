-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Division
import Vive.C.Views.Numeric
import Vive.C.Views.Motion.Storage

/-! Scalar calculations in mixed workers may guard a store or
    snapshot the operands of a division. Both forms end in an
    explicit continuation and keep the descriptor heap intact. -/
namespace Vive.C.Views
open Scalar (Expr Place Fragment)

structure Guarded where
  condition : Expr
  refusal : String
  dst : Place
  expr : Expr
  finish : String
  deriving DecidableEq, Repr

def Guarded.read : Fragment → Option Guarded
  | ⟨[],[.branch test_ no,.assign (.outer p) e],ok⟩ => some ⟨test_,no,p,e,ok⟩
  | _ => none

def Guarded.step (d : Guarded) (vars : Vars) (s : Slots) : Option (String × Slots) := do
  let get := lookup vars s
  if ← test get d.condition then return (d.refusal,s)
  return (d.finish,← putWord vars s d.dst (← value get d.expr))

inductive Calculation where
  | guarded (g : Guarded)
  | division (d : Division)
  | batch (b : Motion.Batch)
  | saved (u : Motion.Use)
  | numeric (f : Floating.Fragment)
  deriving DecidableEq, Repr

def Calculation.read (f : Fragment) : Option Calculation :=
  (Guarded.read f).map .guarded <|> (Division.read f).map .division

def Calculation.step : Calculation → Vars → Slots → Option (String × Slots)
  | .guarded g => g.step
  | .division d => d.step
  | .batch b => b.step
  | .saved u => u.step
  | .numeric f => Numeric.compute f Numeric.reference

def Calculation.targets : Calculation → List String
  | .guarded g => [g.finish,g.refusal]
  | .division d => d.finish :: d.zero.toList
  | .batch b => [b.target]
  | .saved u => [u.target]
  | .numeric f => Numeric.targets f

def Calculation.touched (vars : Vars) (home : Nat) : Calculation → Bool
  | .guarded g => number? vars g.dst == some home
  | .division d => d.quotient.bind (number? vars) == some home || d.remainder.bind (number? vars) == some home
  | .batch _ => false
  | .saved u => number? vars u.dst == some home
  | .numeric f => number? vars f.dst == some home

end Vive.C.Views
