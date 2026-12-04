-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Order
import ViveProofs.Libraries.BTree.Cursor.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

/-- A directed bound uses the caller's exact strictness flag. -/
structure Mark (v : Arena) where
  needle : Value
  valid : v.projection.Ready needle
  strict : UInt64

def Mark.query (x : Mark v) (b : Bool) : Query v := ⟨x.needle,x.valid,x.strict,dir b⟩
abbrev Bound (v : Arena) := Option (Mark v)
def Bound.cut (x : Bound v) (b : Bool) (k : Nat) : Prop :=
  match x with
  | none => k = if b then v.n else 0
  | some a => (a.query b).Cut k

theorem Bound.low (h : Bound.cut (v:=v) x b k) : k ≤ v.n := by
  cases x
  · cases b <;> simp [cut] at h <;> omega
  · exact h.1

theorem Bound.exists_cut (x : Bound v) (b : Bool) : ∃ k, x.cut b k := by
  cases x
  · exact ⟨_,rfl⟩
  · exact Query.exists_cut _

theorem Bound.unique (x : Bound v) (a : x.cut b i) (c : x.cut b j) : i = j := by
  cases x
  · exact Eq.trans a (Eq.symm c)
  · exact Query.Cut.unique a c

def Bound.allowed {v : Arena} (x : Bound v) (b : Bool) (i : Nat) : Prop :=
  match x with
  | none => True
  | some a =>
    let fst := if b then v.key i else a.needle
    let snd := if b then a.needle else v.key i
    if a.strict = 0 then v.order.le fst snd else ¬v.order.le snd fst

theorem Bound.allows (x : Bound v) (h : x.cut b k) (here : i < v.n) :
    (if b then i < k else k ≤ i) ↔ x.allowed b i := by
  cases x with
  | none => cases b <;> simp [cut] at h <;> simp [allowed,h,here]
  | some a =>
    have ok := h.2 i here
    cases b <;> by_cases z : a.strict = 0 <;>
      simp [Mark.query,Query.left,Query.equalLeft,dir,z,allowed] at ok ⊢
    · rw [←Nat.not_lt,ok]; simp
    · rw [←Nat.not_lt,ok]
    · exact ok
    · exact ok

structure Window (low high : Bound v) (x : Interval) : Prop where
  front : low.cut false x.lo
  back : high.cut true x.hi

theorem Window.choose (l r : Bound v) : ∃ x, Window l r x := by
  obtain ⟨a,p⟩ := l.exists_cut false
  obtain ⟨b,q⟩ := r.exists_cut true
  exact ⟨⟨a,b⟩,p,q⟩

theorem Window.contains {lo hi : Bound v} (w : Window lo hi x) (i : Nat) :
    x.has i ↔ i < v.n ∧ lo.allowed false i ∧ hi.allowed true i := by
  have length := Bound.low w.back
  by_cases lt : i < v.n
  · simpa [lt,Interval.has] using and_congr (lo.allows w.front lt) (hi.allows w.back lt)
  · unfold Interval.has; omega

/-- Even reversed or doubly excluded equal bounds are admitted for
    an empty tree. The ordinary comparison uses the declared key order. -/
def Compatible {v : Arena} (a d : Bound v) :=
  match a,d with
  | some l,some r => v.n=0 ∨ (v.order.le l.needle r.needle ∧
      (¬v.order.le r.needle l.needle ∨ l.strict=0 ∨ r.strict=0))
  | _,_ => True

def Bound.input (x : Bound v) : Cursor.Open.Needle := x.map fun a => (a.needle,a.strict)
abbrev opening (p : Checked) (q : CheckedProc) (v : Arena) (x : Bound v) := Cursor.Open.Body_ p q v.projection x.isSome

theorem start (v : Arena) (x : Bound v) (g : opening p q v x) (shape : Shape v z) (h : x.cut b k) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (Cursor.Open.inner v x.input (dir b) k none)) m
      out.isSome (Cursor.Open.inner v x.input (dir b) k out) mem ∧ Acquired v (dir b) k pol (needed v z) m out mem := by
  cases x with
  | none =>
    have eq : k = Start.position v (dir b) := by cases b <;> exact h
    rw [eq]
    exact Start.worker g v (dir b) shape
  | some mark => exact Seek.worker g (mark.query b) h shape

end Range

end ViveProofs.Libraries.BTree
