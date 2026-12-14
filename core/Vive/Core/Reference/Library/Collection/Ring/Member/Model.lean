-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Request
import Vive.Core.Reference.Library.OwnerKey.Equal
import Vive.Core.Reference.Library.WordVector.Comparison

namespace Vive.Core.Reference.Library.Collection.Ring.Member
open Machine

structure Keys (α : Type) where
  value : α → Value
  same : α → α → Bool
  size : α → Nat

def words : Keys UInt64 := ⟨.word,(· == ·),fun _ => 0⟩
def owners : Keys OwnerKey.Key := ⟨OwnerKey.Key.owner,OwnerKey.Key.same,(·.cells.size)⟩

def arg (v : Value) := some (Value.reference v)
def bit (b : Bool) : UInt64 := if b then 1 else 0
def Keys.args (k : Keys α) (x y : α) (b : Bool) := #[arg (k.value x),arg (k.value y),word (bit b)]
def Keys.fuel (k : Keys α) (y : α) := 6*k.size y+7
def Evaluates (k : Keys α) (p : Checked) (q : CheckedProc) :=
  ∀ policy mem x y, Returns p policy (k.fuel y) (Machine.frame q (k.args x y true)) mem true
    (k.args x y (k.same x y)) mem

def word? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (PLift (Evaluates words p q)) := do
  let c ← body? q (WordVector.Comparison.code .equal) 2
  return ⟨fun _ _ x y => (WordVector.Comparison.compares .equal c.down x y 1).extend (by change 4 ≤ 7;decide)⟩

def owner? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (PLift (Evaluates owners p q)) := do
  let c ← OwnerKey.Equal.certify? q
  return ⟨fun _ _ x y => OwnerKey.Equal.Certificate.compares c.down x y 1⟩

/-- The resident representation is determined at every live index.
    Identity is kept even when equality compares only the stored words. -/
structure Input (k : Keys α) extends Request where
  needle : α
  item : Nat → α
  resident : ∀ j < ring.len, ring.at_ j = k.value (item j)

namespace Input
variable {k : Keys α} (r : Input k)

def hit (j : Nat) := k.same (r.item j) r.needle
def search (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => r.hit i || search (i+1) n

theorem search_iff (i n : Nat) : r.search i n = true ↔ ∃ j, i ≤ j ∧ j < i+n ∧ r.hit j = true := by
  induction n generalizing i with
  | zero =>
    simp only [search,Nat.add_zero,Bool.false_eq_true,false_iff]
    rintro ⟨j,a,b,_⟩
    omega
  | succ n ih =>
    rw [search,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨j,a,b,h⟩)
      · exact ⟨i,by omega,by omega,h⟩
      · exact ⟨j,by omega,by omega,h⟩
    · rintro ⟨j,a,b,h⟩
      by_cases e : i=j
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨j,by omega,by omega,h⟩

theorem split (a b i : Nat) : r.search i (a+b) = (r.search i a || r.search (i+a) b) := by
  induction a generalizing i with
  | zero => simp [search]
  | succ a ih =>
    rw [Nat.succ_add,search,search,ih,show i+1+a=i+(a+1) by omega,Bool.or_assoc]

def args (out : Option Value) : Slots := #[some (.reference r.ring.value),some (.reference (k.value r.needle)),out]
def work := r.ring.len * (1+k.size r.needle)
def spec : Adapter.Call :=
  ⟨r.args none,r.mem,r.policy,r.work,true,r.args (word (bit (r.search 0 r.ring.len))),r.mem⟩
end Input
end Vive.Core.Reference.Library.Collection.Ring.Member
