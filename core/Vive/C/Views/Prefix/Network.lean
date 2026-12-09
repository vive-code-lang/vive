-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.WordEquality
import Vive.Core.IR.ByteLayout

/-! A shuffle combines an unsigned cell with a selected cell of the
    preceding vector or its constant padding vector. Keep every mask
    position read from C, including the final carry broadcast. -/
namespace Vive.C.Views.Prefix
open Core (ByteLayout)
open Core.IR (Bin)

abbrev trim (layout : ByteLayout) (v : UInt64) := v &&& layout.maxValue
abbrev Positions := List Nat

structure Shuffles where
  width : Nat
  stages : Array Positions
  broadcast : Positions
  deriving Repr, DecidableEq

def Shuffles.route (n : Shuffles) (i j : Nat) := (n.stages[i]?.bind (·[j]?))

def Shuffles.spin (n : Shuffles) (pad : α) (mix : α → α → α) (read : Nat → α) : Nat → Nat → α
  | 0,j => read j
  | r+1,j =>
    let k := (n.route r j).getD n.width
    let x := n.spin pad mix read r j
    let y := if k < n.width then n.spin pad mix read r k else pad
    mix x y

def Shuffles.carry (n : Shuffles) (lanes : Nat → α) (j : Nat) :=
  lanes (n.broadcast[j]?.getD 0)

/-- Both shuffle operands have `width` elements. The second operand
    is the same constant in every lane. -/
abbrev Shuffles.ordered (n : Shuffles) : Prop :=
  n.width = 2^n.stages.size ∧
  (∀ i : Fin n.stages.size, (n.stages[i.val]).length = n.width ∧
    ∀ j : Fin n.width, n.route i j = some (if j.val < 2^i.val then n.width else j.val - 2^i.val)) ∧
  n.broadcast = List.replicate n.width (n.width - 1)

structure Network extends Shuffles where
  layout : ByteLayout
  op : Bin
  pad : UInt64
  deriving Repr, DecidableEq

def Network.round (n : Network) (read : Nat → UInt64) : Nat → Nat → UInt64 :=
  n.spin (trim n.layout n.pad) (fun x y => trim n.layout (n.op.eval x y)) (trim n.layout ∘ read)

def Network.lane (n : Network) (read : Nat → UInt64) (seed : UInt64) (j : Nat) :=
  trim n.layout (n.op.eval (n.round read n.stages.size j) (trim n.layout seed))

end Vive.C.Views.Prefix
