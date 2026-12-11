-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Guard
import Vive.C.Views.Mapping.Formula

/-! A point index is a fixed caller word plus a displacement
    and a constant stride times the current column group. Arithmetic
    on the C words has its usual modulo interpretation. -/
namespace Vive.C.Views.Affine
open Mapping.Facts (Input Formula)
open Scalar (Place Expr)

structure Form where
  base : Option Nat := none
  step : Nat := 0
  offset : Nat := 0
  divisor : Nat := 1
  deriving DecidableEq, Repr

def col : Form := {step := 1}
def advanced : Form := {step := 1,offset := 1}
def source (i : Nat) : Form := {base := some i}
def num (n : UInt64) : Form := {offset := n.toNat}

def Form.plus (a b : Form) : Option Form := do
  guard (!(a.base.isSome && b.base.isSome))
  if a.divisor ≠ b.divisor ∧ a.step ≠ 0 ∧ b.step ≠ 0 then none
  else some ⟨a.base <|> b.base,a.step+b.step,a.offset+b.offset,if a.step=0 then b.divisor else a.divisor⟩

def Form.times (a : Form) (k : Nat) := if a.base.isSome then none else some {a with step := a.step*k,offset := a.offset*k}

def Form.literal (f : Form) := f.base = none ∧ f.step = 0
instance : Decidable (Form.literal f) := by unfold Form.literal; infer_instance

def binary (op : Core.IR.Bin) (a b : Form) :=
  match op with
  | .add => a.plus b
  | .mul => if b.literal then a.times b.offset else if a.literal then b.times a.offset else none
  | .shr => if a=col ∧ b.literal then some {col with divisor:=2^(b.offset.toUInt64 % 64).toNat} else none
  | .shl => if b.literal then a.times (2^(b.offset.toUInt64 % 64).toNat) else none
  | _ => none

abbrev Env := Nat → Option Form

def known (vars : Vars) (env : Env) (v : Mapping.Facts.Input) : Option Form :=
  match v with
  | .literal n => some (num n)
  | .cell p => (word? vars p).bind env

def formula (vars : Vars) (env : Env) (f : Formula) : Option Form := do
  match f with
  | .read x => known vars env x
  | .binary (.full op) l r => binary op (← known vars env l) (← known vars env r)
  | _ => none

def analyze (vars : Vars) (env : Env) (e : Expr) :=
  (Mapping.Facts.read? e).bind fun f => formula vars env f.val

def slotKey (vars : Vars) (i : Nat) : Key → Bool
  | .length _ => false
  | .slot p => word? vars p == some i

def seed (vars : Vars) (g : Guard) (idx : Nat) : Env := fun i =>
  if idx=i then some col else if g.kept.any (slotKey vars i) then some (source i) else none

end Vive.C.Views.Affine
