-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word
import Vive.Core.SSA.Names

namespace Vive.Core.Loops

/-- One symbolic SSA word in Core's word ring. Arithmetic on coefficients
    has the same width as the operations it summarizes. -/
structure Linear where
  atom : Option SSA.Value
  scale : UInt64
  offset : UInt64
  deriving BEq, Repr, Inhabited

namespace Linear

def eval (e : Linear) (env : SSA.Value → UInt64) : UInt64 :=
  e.scale * e.atom.elim 0 env + e.offset

def signed (n : UInt64) : Int :=
  if n.toNat < 2^63 then n.toNat else (n.toNat : Int) - UInt64.size

private def make (atom : Option SSA.Value) (scale offset : UInt64) : Linear :=
  if scale == 0 || atom.isNone then ⟨none,0,offset⟩ else ⟨atom,scale,offset⟩

private def times (v : Linear) (k : UInt64) :=
  make v.atom (k * v.scale) (k * v.offset)

private def plus (a b : Linear) : Option Linear := match a.atom,b.atom with
  | none,_ => some {b with offset := a.offset + b.offset}
  | _,none => some {a with offset := a.offset + b.offset}
  | some v,some w => if v == w then some (make a.atom (a.scale+b.scale) (a.offset+b.offset)) else none

def binary (op : IR.Bin) (a b : Linear) : Option Linear := match op with
  | .add => plus a b
  | .sub => plus a (times b (-1))
  | .mul => if a.atom.isNone then some (times b a.offset)
            else if b.atom.isNone then some (times a b.offset) else none
  | .shl => if b.atom.isNone then some (times a (1 <<< (b.offset % 64))) else none
  | _ => none

private theorem make_eval (v k n) (env : SSA.Value → UInt64) :
    (make v k n).eval env = k * v.elim 0 env + n := by
  cases v <;> by_cases h : k = 0 <;> simp [make,eval,h]

private theorem times_eval (v k) (env : SSA.Value → UInt64) :
    (times v k).eval env = k * v.eval env := by
  rw [times,make_eval]
  simp only [eval,UInt64.mul_assoc,UInt64.mul_add]

private theorem plus_eval {a b c : Linear} (hit : plus a b = some c)
    (env : SSA.Value → UInt64) : c.eval env = a.eval env + b.eval env := by
  rcases a with ⟨a,k,x⟩
  rcases b with ⟨b,l,y⟩
  cases a with
  | none =>
    cases b <;> simp [plus] at hit <;> subst c <;> simp [eval] <;> ac_rfl
  | some v =>
    cases b with
    | none => simp [plus] at hit; subst c; simp [eval,UInt64.add_assoc]
    | some w =>
      by_cases eq : v = w
      · subst w
        simp [plus] at hit
        subst c
        rw [make_eval]
        simp only [eval,Option.elim_some,UInt64.add_mul]
        ac_rfl
      · simp [plus,eq] at hit

private theorem shiftScale (x n : UInt64) : (1 <<< n) * x = x <<< n := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_mul, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, UInt64.reduceToNat,
    Nat.one_mul, Nat.mod_mul_mod]
  rw [Nat.mul_comm]

/-- The scalar operation and its projected expression agree on every word,
    including computations with intermediate overflow. -/
theorem binary_eval {op a b c} (hit : binary op a b = some c) (env : SSA.Value → UInt64) :
    c.eval env = op.eval (a.eval env) (b.eval env) := by
  cases op <;> simp only [binary,IR.Bin.eval] at hit ⊢
  case add => exact plus_eval hit env
  case sub =>
    rw [plus_eval hit, times_eval, UInt64.sub_eq_add_neg, UInt64.neg_eq_neg_one_mul (b.eval env)]
  case mul =>
    by_cases x : a.atom.isNone
    · simp [x] at hit; subst c
      have h := Option.isNone_iff_eq_none.mp x
      rw [times_eval]
      simp [eval,h]
    · by_cases y : b.atom.isNone
      · simp [x,y] at hit; subst c
        have h := Option.isNone_iff_eq_none.mp y
        rw [times_eval]
        simp [eval,h,UInt64.mul_comm]
      · simp [x,y] at hit
  case shl =>
    by_cases y : b.atom.isNone
    · simp [y] at hit; subst c
      have h := Option.isNone_iff_eq_none.mp y
      rw [times_eval,shiftScale]
      simp [eval,h]
    · simp [y] at hit
  all_goals contradiction

end Linear
end Vive.Core.Loops
