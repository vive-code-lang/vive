-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Terms

/-! Index path assumptions by an input involved in the comparison.
    A bucket is a subset of the assumptions. Querying its members
    preserves soundness for compound expressions and for hash collisions. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Tests := List Test

def Tests.hold (xs : Tests) (v : Inputs) := ∀ t ∈ xs, t.holds v

private def key (x y : Nat) := if x = 0 then y else x

def Term.bucket : Term → Nat
  | .lit _ => 0
  | .input i => i+1
  | .count _ x => x.bucket
  | .bin _ a b | .quotient _ a b | .select _ a b _ _ => key a.bucket b.bucket

private abbrev Table := Std.HashMap Nat Tests
private def bucketAt (m : Table) (i : Nat) := m[i]?.getD []

structure Facts where
  rules : Tests
  table : Table
  subset : ∀ k, bucketAt table k ⊆ rules

namespace Facts

def holds (f : Facts) (v : Inputs) := f.rules.hold v
def entails (facts : Facts) (t : Test) := ∀ v, facts.holds v → t.holds v

def empty : Facts := ⟨[],{},by simp [bucketAt]⟩

@[simp] theorem empty_valid : empty.holds v := by simp [holds,Tests.hold,empty]

def about (f : Facts) (x y : Term) : List Test := bucketAt f.table (key x.bucket y.bucket)
def relevant (f : Facts) (x y : Term) : f.about x y ⊆ f.rules := f.subset _

private def attach (f : Facts) (i : Nat) (t : Test) (hit : t ∈ f.rules) : Facts where
  rules := f.rules
  table := f.table.insert i (t :: bucketAt f.table i)
  subset := by
    intro k p seen
    by_cases h : i = k
    · subst k
      have : p = t ∨ p ∈ bucketAt f.table i := by simpa [bucketAt] using seen
      exact this.elim (fun e => e ▸ hit) (fun a => f.subset i a)
    · apply f.subset k; simpa [bucketAt,Std.HashMap.getElem?_insert,h] using seen

def insert (f : Facts) (t : Test) : Facts :=
  let extended : Facts := ⟨t::f.rules,f.table,fun i _ h => List.mem_cons_of_mem _ (f.subset i h)⟩
  let x := t.left.bucket
  let y := t.right.bucket
  let left := extended.attach (key x y) t (List.mem_cons_self ..)
  if x = y ∨ x = 0 ∨ y = 0 then left else left.attach y t (List.mem_cons_self ..)

theorem add {f : Facts} {t : Test} (h : f.holds v) (p : t.holds v) : (f.insert t).holds v := by
  have : (f.insert t).rules = t::f.rules := by unfold insert; dsimp only; split <;> rfl
  rw [holds,this]; exact List.forall_mem_cons.mpr ⟨p,h⟩

def includeAll (f : Facts) (more : Tests) : Facts := more.foldr (fun t fs => fs.insert t) f

theorem includes {f : Facts} (h : f.holds v) (ok : Tests.hold ts v) : (f.includeAll ts).holds v := by
  induction ts with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact add (ih b) a

end Facts

end Vive.Compiler.Correspondence.Lexical
