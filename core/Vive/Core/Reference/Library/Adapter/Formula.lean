-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Diagram
import Vive.Core.IR.WordEquality

/-! Symbolic word expressions for path-dependent arithmetic.
    Constants fold as they do in the reader. A decision diagram
    supplies the branch outcomes for one class of inputs. -/
namespace Vive.Core.Reference.Library.Adapter

inductive Formula (A : Type) (F : Type := Empty) where
  | lit (x : UInt64)
  | var (k : A)
  | bin (f : IR.Bin) (x y : Formula A F)
  | zeros (end_ : Vive.BitEnd) (x : Formula A F)
  | invoke (fn : F) (x y : Formula A F)
  deriving DecidableEq

namespace Formula
variable {A F : Type}
def evalWith (val : A → UInt64) (fn : F → UInt64 → UInt64 → UInt64) : Formula A F → UInt64
  | .lit x => x
  | .var i => val i
  | .bin f a b => f.eval (evalWith val fn a) (evalWith val fn b)
  | .zeros s a => s.count (evalWith val fn a)
  | .invoke f a b => fn f (evalWith val fn a) (evalWith val fn b)
def eval (val : A → UInt64) : Formula A → UInt64 := evalWith val Empty.elim
def binary (f : IR.Bin) (a b : Formula A F) := match a,b with
  | .lit x,.lit y => lit (f.eval x y)
  | _,_ => bin f a b
theorem evalWith_binary (f : IR.Bin) (u) (fn) (a b : Formula A F) :
    (binary f a b).evalWith u fn = f.eval (a.evalWith u fn) (b.evalWith u fn) := by
  cases a <;> cases b <;> rfl
theorem eval_apply (f : IR.Bin) (u) (a b : Formula A) : (binary f a b).eval u = f.eval (a.eval u) (b.eval u) := evalWith_binary ..

instance (n : Nat) : OfNat (Formula A F) n := ⟨lit n.toUInt64⟩
instance : Add (Formula A F) := ⟨binary .add⟩
instance : Sub (Formula A F) := ⟨binary .sub⟩
instance : AndOp (Formula A F) := ⟨binary .band⟩
instance : OrOp (Formula A F) := ⟨binary .bor⟩
instance : Xor (Formula A F) := ⟨binary .xor⟩
instance : ShiftRight (Formula A F) := ⟨binary .shr⟩
instance : ShiftLeft (Formula A F) := ⟨binary .shl⟩
@[simp] theorem eval_num (n : Nat) (u : A → UInt64) : (OfNat.ofNat n : Formula A).eval u = n.toUInt64 := rfl
@[simp] theorem eval_lit (n : UInt64) (u : A → UInt64) : (lit n).eval u = n := rfl
@[simp] theorem eval_add (u) (a b : Formula A) :
    (a + b).eval u = IR.Bin.add.eval (a.eval u) (b.eval u) := eval_apply ..
@[simp] theorem eval_sub (u) (a b : Formula A) :
    (a - b).eval u = IR.Bin.sub.eval (a.eval u) (b.eval u) := eval_apply ..
@[simp] theorem eval_band (u) (a b : Formula A) :
    (a &&& b).eval u = IR.Bin.band.eval (a.eval u) (b.eval u) := eval_apply ..
@[simp] theorem eval_bor (u) (a b : Formula A) :
    (a ||| b).eval u = IR.Bin.bor.eval (a.eval u) (b.eval u) := eval_apply ..
@[simp] theorem eval_xor (u) (a b : Formula A) :
    (a ^^^ b).eval u = IR.Bin.xor.eval (a.eval u) (b.eval u) := eval_apply ..
@[simp] theorem eval_shr (u) (a b : Formula A) :
    (a >>> b).eval u = IR.Bin.shr.eval (a.eval u) (b.eval u) := eval_apply ..
@[simp] theorem eval_shl (u) (a b : Formula A) :
    (a <<< b).eval u = IR.Bin.shl.eval (a.eval u) (b.eval u) := eval_apply ..

def asNumber (x : Formula A F) : Number (Formula A F) := match x with | .lit n => .lit n | _ => .ref x
def get : Number (Formula A F) → Formula A F | .lit n => lit n | .ref x => x

structure Test (A : Type) where
  op : IR.Cmp
  lhs : Formula A
  rhs : Formula A
  deriving DecidableEq
def Test.run (u : A → UInt64) (t : Test A) := t.op.eval (t.lhs.eval u) (t.rhs.eval u)
abbrev Tree (A R : Type) := Diagram (Test A) R
def route (t : Tree A R) (u : A → UInt64) := t.choose (Test.run u)
def choose (t : Tree A R) (v : World I A V) (x : I) := route t (v x).scalar
abbrev Input (v : World I A V) (t : Tree A R) := Sample (choose t v)

theorem chosen (x : Input v t b) : b.out = t.eval (Test.run (v x.val).scalar) :=
  (congrArg Diagram.Leaf.out x.property).symm.trans (Diagram.outcome ..)
def adapt (e : Env A V) : Env (Formula A) V := {e with scalar := eval e.scalar}
abbrev world (v : World I A V) (t : Tree A R) (b : t.Leaf) := fun x : Input v t b => adapt (v x.val)
theorem number (e : Env A V) (n : Number (Formula A)) : (get n).eval e.scalar = (adapt e).number n := by cases n <;> rfl
theorem asNumber_eq (e : Env A V) (n : Formula A) : (adapt e).number n.asNumber = n.eval e.scalar := by cases n <;> rfl
end Formula

end Vive.Core.Reference.Library.Adapter
