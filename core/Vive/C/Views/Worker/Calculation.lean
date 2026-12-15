-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Division
import Vive.C.Views.Worker.Scoped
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
  | ⟨[t],[.branch test_ no,.assign (.temp 0) e@(.cast u _),.assign (.outer p) (.load (.temp 0))],ok⟩ =>
    if t = u then some ⟨test_,no,p,e,ok⟩ else none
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
  | checked (b : Scoped.Body)
  | numeric (f : Floating.Fragment)
  deriving DecidableEq, Repr

def Calculation.read (f : Fragment) : Option Calculation :=
  (Guarded.read f).map .guarded <|> (Division.read f).map .division

def Calculation.step : Calculation → Vars → Slots → Option (String × Slots)
  | .guarded g => g.step
  | .division d => d.step
  | .batch b => b.step
  | .saved u => u.step
  | .checked b => Scoped.fragment b.code
  | .numeric f => Numeric.compute f Numeric.reference

def Calculation.targets : Calculation → List String
  | .guarded g => [g.finish,g.refusal]
  | .division d => d.finish :: d.zero.toList
  | .batch b => [b.target]
  | .saved u => [u.target]
  | .checked b => [b.code.next,b.refusal]
  | .numeric f => Numeric.targets f

def Calculation.touched (vars : Vars) (home : Nat) : Calculation → Bool
  | .guarded g => scalar? vars g.dst == some home
  | .division d => d.quotient.bind (scalar? vars) == some home || d.remainder.bind (scalar? vars) == some home
  | .batch _ => false
  | .saved u => scalar? vars u.dst == some home
  | .checked b => scalar? vars b.dst == some home
  | .numeric f => scalar? vars f.dst == some home

end Vive.C.Views
