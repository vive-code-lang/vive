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

inductive Calculates (get : Homes) : Expr → Field → Prop where
  | affine (h : Computes get e v) : Calculates get e (.affine v)
  | pair (tag : operator ir = some op) (x : Calculates get a u) (y : Calculates get b v) :
      Calculates get (.binary op a b) (.binary ir u v)
  | shift (tag : shifted ir = some op) (x : Calculates get a u) (y : Calculates get b v) :
      Calculates get (.binary op a (.binary .band b (.literal .int 63))) (.binary ir u v)

def calculate? (get : Homes) : (e : Expr) → Option {x // Calculates get e x}
  | .binary op a (.binary .band b (.literal .int 63)) => do
    if let some v := compute? get (.binary op a (.binary .band b (.literal .int 63))) then return ⟨_,.affine v.property⟩
    let ir ← shift? op
    let x ← calculate? get a
    let y ← calculate? get b
    return ⟨_,.shift ir.property x.property y.property⟩
  | .binary op a b => do
    if let some v := compute? get (.binary op a b) then return ⟨_,.affine v.property⟩
    let ir ← operator? op
    let x ← calculate? get a
    let y ← calculate? get b
    return ⟨_,.pair ir.property x.property y.property⟩
  | e => do return ⟨_,.affine (← compute? get e).property⟩

def Field.lane? : Field → Option Lane
  | .affine x => some x
  | .binary .. => none

open C.Views.Iteration (bindName)

/-- Resolve an affine private word at a later declaration without
    expanding its expression again. This is its value before any lap. -/
inductive Declarations : Homes → List Memo → List Field → Prop where
  | nil {get : Homes} : Declarations get [] []
  | next {get : Homes} {m : Memo} (h : Calculates get m.initial x) (progress : x.progress m.step = some y)
      (rest : Declarations (bindName get m.name x.lane?) ms xs) :
      Declarations get (m::ms) (y::xs)

abbrev Declared (vars : Vars) := Declarations (homes vars unit)

def declared? (vars : Vars) (ms : List Memo) : Option {ls // Declared vars ms ls} := go (homes vars unit) ms
where
  go (get : Homes) : (xs : List Memo) → Option {ls // Declarations get xs ls}
    | [] => some ⟨_,.nil⟩
    | m::rest => do
      let x ← calculate? get m.initial
      match eq : x.val.progress m.step with
      | none => none
      | some y => return ⟨y::_,.next x.property eq (← go (bindName get m.name x.val.lane?) rest).property⟩

end Vive.Core.Native.ViewC.Iteration
