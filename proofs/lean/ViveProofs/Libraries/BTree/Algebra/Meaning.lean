-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Model

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

/-- A set of keys, modulo the declared projection's equivalence. -/
abbrev Keys := Value → Prop
abbrev Ord_ := IndexedSort.Order Value
def tie (o : Ord_) (x y : Value) := o.le x y ∧ o.le y x
def before (o : Ord_) (x y : Value) := o.le x y ∧ ¬o.le y x
def later (o : Ord_) (x : Value) (s : Keys) := ∀ v, s v → before o x v
def closed (o : Ord_) (s : Keys) := ∀ {x y}, tie o x y → s x → s y
def nil : Keys := fun _ => False

theorem tie_refl (o : Ord_) (x : Value) : tie o x x := ⟨o.refl _,o.refl _⟩
theorem tie_symm (h : tie o x y) : tie o y x := ⟨h.2,h.1⟩
theorem tie_trans (a : tie o x y) (b : tie o y z) : tie o x z := ⟨o.trans a.1 b.1,o.trans b.2 a.2⟩
theorem transR (a : before o x y) (b : o.le y z) : before o x z := ⟨o.trans a.1 b,fun e => a.2 (o.trans b e)⟩
theorem transL (a : o.le x y) (b : before o y z) : before o x z := ⟨o.trans a b.1,fun e => b.2 (o.trans e a)⟩

theorem change (s : closed o p) (h : tie o x y) : p y ↔ p x := ⟨s (tie_symm h),s h⟩
theorem empty (h : ∀ x, ¬p x) : p = nil := funext fun x => propext (iff_false_intro (h x))

inductive Kind where | union | intersection | difference | symmetric
  deriving DecidableEq

def Kind.test : Kind → Prop → Prop → Prop
  | .union,a,b => a ∨ b
  | .intersection,a,b => a ∧ b
  | .difference,a,b => a ∧ ¬b
  | .symmetric,a,b => (a ∧ ¬b) ∨ (¬a ∧ b)

def Kind.select (k : Kind) (a b : Keys) : Keys := fun y => k.test (a y) (b y)
def Kind.admit : Kind → Bool → Bool → Bool
  | .union,a,b => a || b
  | .intersection,a,b => a && b
  | .difference,a,b => a && !b
  | .symmetric,a,b => a != b

theorem Kind.admits (k : Kind) (a b : Bool) : k.test (a=true) (b=true) ↔ k.admit a b = true := by
  cases k <;> cases a <;> cases b <;> simp [test,admit]

theorem Kind.some_ {k : Kind} (h : k.test x y) : x ∨ y := by
  cases k
  · exact h
  · exact .inl h.1
  · exact .inl h.1
  · exact h.elim (fun e => .inl e.1) (fun e => .inr e.2)

def filter (want : Bool) (stream against : Keys) : Keys := fun k => stream k ∧ (against k ↔ want = true)

/-- One stream advance can expose a key or silently skip it. Each
    observed key is minimal and its entire equivalence class disappears. -/
structure Visit (o : Ord_) (x : Value) (yield : Bool) (src dst : Keys) : Prop where
  partition : ∀ y, src y ↔ (yield = true ∧ tie o x y) ∨ dst y
  ahead : later o x dst

namespace Visit

variable {o : Ord_} {x : Value} {l r a b : Keys} {i j : Bool}

theorem absent (h : later o x a) : Visit o x false a a := ⟨by simp,h⟩

theorem omit_ (h : Visit o x false l a) : l = a := funext fun y => propext (by simpa using h.partition y)

theorem returned (h : Visit o x true l a) : l x := (h.partition x).mpr (.inl ⟨rfl,tie_refl o x⟩)

theorem least (h : Visit o x true l a) (present : l z) : o.le x z :=
  ((h.partition z).mp present).elim (fun h => h.2.1) (fun yes => (h.ahead z yes).1)

theorem rekey (h : Visit o y i l a) (eq : tie o x y) : Visit o x i l a := by
  refine ⟨fun z => ?_,fun v p => transL eq.1 (h.ahead v p)⟩
  have same : tie o y z ↔ tie o x z := ⟨tie_trans eq,tie_trans (tie_symm eq)⟩
  rw [h.partition,same]

theorem combine (k : Kind) (one : Visit o x i l a) (two : Visit o x j r b) :
    Visit o x (k.admit i j) (k.select l r) (k.select a b) := by
  refine ⟨fun z => ?_,fun z h => (Kind.some_ h).elim (one.ahead z) (two.ahead z)⟩
  unfold Kind.select
  rw [one.partition,two.partition]
  by_cases eq : tie o x z
  · have na : ¬a z := fun h => (one.ahead z h).2 eq.2
    have nb : ¬b z := fun h => (two.ahead z h).2 eq.2
    have zero : ¬k.test False False := fun h => (Kind.some_ h).elim id id
    simp [eq,na,nb,zero,Kind.admits]
  · simp [eq]

theorem select (one : Visit o x true l a) (same : closed o r) (found : r x ↔ i = true) (want : Bool) :
    Visit o x (i == want) (filter want l r) (filter want a r) := by
  refine ⟨fun z => ?_,fun z h => one.ahead z h.1⟩
  unfold filter
  rw [one.partition]
  by_cases eq : tie o x z
  · have na : ¬a z := fun h => (one.ahead z h).2 eq.2
    cases i <;> cases want <;> simp [eq,change same eq,found,na]
  · simp [eq]

end Visit

end Algebra

end ViveProofs.Libraries.BTree
