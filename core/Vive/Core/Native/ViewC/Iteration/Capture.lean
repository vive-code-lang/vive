-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Iteration.Arithmetic
import Vive.Core.Native.ViewC.Rules

/-! A cached field may be an affine word or a computation on
    loop-invariant operands. The entry value and each use recover
    the same expression tree in terms of the source frame. -/
namespace Vive.Core.Native.ViewC.Iteration
open Ordinal (Lane)
open C.Scalar (Expr Binary)
open C.Views (Vars)
open C.Views.Iteration (Memo)

inductive Field where
  | affine (v : Lane)
  | binary (op : Bin) (x y : Field)
  deriving DecidableEq, Repr

def Field.lanes : Field → List Lane
  | .affine x => [x]
  | .binary _ a b => a.lanes ++ b.lanes

def Field.fixed : Field → Bool
  | .affine x => x.step == 0
  | .binary _ a b => a.fixed && b.fixed

def Field.progress (step : UInt64) : Field → Option Field
  | .affine v => some (.affine {v with step := step.toInt64.toInt})
  | v => if step == 0 && v.fixed then some v else none

inductive Calculates (vars : Vars) (get : Lookup) : Expr → Field → Prop where
  | affine (h : Computes vars get e v) : Calculates vars get e (.affine v)
  | pair (tag : operator ir = some op) (x : Calculates vars get a u) (y : Calculates vars get b v) :
      Calculates vars get (.binary op a b) (.binary ir u v)
  | shift (tag : shifted ir = some op) (x : Calculates vars get a u) (y : Calculates vars get b v) :
      Calculates vars get (.binary op a (.binary .band b (.literal .int 63))) (.binary ir u v)

def calculate? (vars : Vars) (get : Lookup) : (e : Expr) → Option {x // Calculates vars get e x}
  | .binary op a (.binary .band b (.literal .int 63)) => do
    if let some v := compute? vars get (.binary op a (.binary .band b (.literal .int 63))) then return ⟨_,.affine v.property⟩
    let ir ← shift? op
    let x ← calculate? vars get a
    let y ← calculate? vars get b
    return ⟨_,.shift ir.property x.property y.property⟩
  | .binary op a b => do
    if let some v := compute? vars get (.binary op a b) then return ⟨_,.affine v.property⟩
    let ir ← operator? op
    let x ← calculate? vars get a
    let y ← calculate? vars get b
    return ⟨_,.pair ir.property x.property y.property⟩
  | e => do return ⟨_,.affine (← compute? vars get e).property⟩

inductive Declared (vars : Vars) : List Memo → List Field → Prop where
  | nil : Declared vars [] []
  | next {m : Memo} (h : Calculates vars unit m.initial x) (progress : x.progress m.step = some y) (rest : Declared vars ms xs) :
      Declared vars (m::ms) (y::xs)

def declared? (vars : Vars) : (xs : List Memo) → Option {ls // Declared vars xs ls}
  | [] => some ⟨_,.nil⟩
  | m::rest => do
    let h ← calculate? vars unit m.initial
    match eq : h.val.progress m.step with
    | none => none
    | some y => return ⟨y::_,.next h.property eq (← declared? vars rest).property⟩

end Vive.Core.Native.ViewC.Iteration
