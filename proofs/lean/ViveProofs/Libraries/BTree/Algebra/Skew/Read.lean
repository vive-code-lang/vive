-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Take
import ViveProofs.Libraries.BTree.Algebra.Progress

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Skew

def code (peek find take skip : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.call peek [] [0, 2, 8, 6] []) 2 11,
   .step (.call find [] [1, 6, 7] []) 12 14,
   .step (.set 9 (.lit 1)) 4 4,
   .jump 6,
   .step (.set 9 (.lit 0)) 6 6,
   .step (.cmp .eq (.reg 9) (.reg 3)) 7 9,
   .step (.call take [] [0, 2, 4, 5] []) 8 11,
   .ret true,
   .step (.call skip [] [0, 2, 4] []) 10 11,
   .jump 1,
   .ret false,
   .step (.endLoans [6, 7]) 13 13,
   .jump 3,
   .step (.endLoans [6]) 15 15,
   .jump 5]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  peek : Target p
  find : Target p
  take : Target p
  skip : Target p
  body : Body q (code peek.name find.name take.name skip.name) 4
  peekJob : Side.Key.Layout p peek.proc
  findJob : BTree.Set.Layout p find.proc key false
  takeJob : Side.Take.Layout p take.proc
  skipJob : Side.Skip.Layout p skip.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let peek ← target p q 1
  let find ← target p q 2
  let take ← target p q 7
  let skip ← target p q 9
  let body ← body? q (code peek.name find.name take.name skip.name) 4
  return ⟨peek,find,take,skip,body.down,
    ← Side.Key.inspect p peek.proc,
    ← BTree.Set.inspect p find.proc key false,
    ← Side.Take.inspect p take.proc,
    ← Side.Skip.inspect p skip.proc⟩

def args (t : Trees) (w : Bool) (i : Nat) (s : Tape) (hit : Option Nat) :=
  #[Shared.loan t.a,Shared.loan t.b,Side.own t.a i s,word (number w),reg (count_ t.a i),member t.a.toStore hit]
def bank (t : Trees) (w : Bool) (i : Nat) (s : Tape) (u : Bank) :=
  let base := (((u.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (Side.own t.a i s)).put 3 (number w)
  (((base.set 4 (reg (count_ t.a i))).set 5 none).set 6 none).set 7 none
def pos (t : Trees) (w : Bool) (i : Nat) (s : Tape) (u : Bank) := (bank t w i s u).put 8 0

def result (t : Trees) (w : Bool) (i : Nat) (a : Tape) (j : Nat) (b : Tape) (out : Option Nat) :=
  Prepared t.a 0 b j ∧ a.path.Same b.path ∧ Effect t (search t w i) (search t w j) (out.map Origin.left)

def post (t : Trees) (w : Bool) (i : Nat) (a : Tape) (m : Memory) : Post := fun ok vals mem =>
  ∃ j b hit, ok = hit.isSome ∧ vals = args t w j b hit ∧ m = mem ∧ result t w i a j b hit

private theorem find (t : Trees) (g : BTree.Set.Layout p q t.a.projection false) (live : t.leftIn i) :
    ∃ cost r, Returns p pol cost (Machine.frame q (BTree.Set.args t.b (t.a.key i) none none)) m r.isSome
      (BTree.Set.args t.b (t.a.key i) none (member t.b.toStore r)) m ∧ (r.isSome = true ↔ t.appears i 0) := by
  obtain ⟨needle,eq,hit⟩ := Relations.Read.match_ t live
  have w : BTree.Set.Layout p q t.b.projection false := t.order ▸ g
  obtain ⟨cost,ran⟩ := BTree.Set.get (m:=m) (pol:=pol) w needle (Relations.checked t.right)
  rw [eq] at ran
  exact ⟨cost,_,ran,hit⟩

def follow (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (t : Trees) (w : Bool) (i : Nat) (a : Tape) :=
  ∀ yes, (yes = true ↔ t.appears i 0) → i < t.a.n → ∀ s, At p pol q 10 6 m ((pos t w i a s).put 9 (number yes)) (post t w i a m)

theorem read (t : Trees) (g : Layout p q t.a.projection) (ok : Prepared t.a 0 a i) (go : follow p pol q m t w i a) (s : Bank) :
    At p pol q 10 1 m (pos t w i a s) (post t w i a m) := by
  obtain ⟨_,peek⟩ := Side.Key.peek (pol:=pol) (m:=m) g.peekJob ok
  refine At.call g.peek (g.body.site 1) (·.set 6 (Side.key t.a i)) peek rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
  by_cases live : i < t.a.n
  · simp only [Side.key,Relations.Read.forward live,Option.isSome_some,↓reduceIte]
    obtain ⟨_,hit,ran,h⟩ := find (m:=m) (pol:=pol) t g.findJob live
    refine At.call g.find (g.body.site 2) (·.set 7 (member t.b.toStore hit)) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    cases hit with
    | none =>
      refine At.clear (g.body.site 14) 6 rfl (At.jump (g.body.site 15) ?_)
      refine At.write (g.body.site 5) 9 0 rfl ?_
      exact At.rebase (go false h live) rfl
    | some j =>
      refine At.advance (g.body.site 12) (ok:=true) (t:=pos t w i a s) (after:=m) rfl (At.jump (g.body.site 13) ?_)
      refine At.write (g.body.site 3) 9 1 rfl (At.jump (g.body.site 4) ?_)
      exact go true h live s
  · simp only [Side.key,visit,live,↓reduceIte,Option.isSome_none,Bool.false_eq_true]
    exact At.finish (g.body.site 11) (args t w i a none) rfl ⟨i,a,none,rfl,rfl,rfl,ok,.refl _,endSeek (by omega),rfl⟩

end Skew

end Algebra

end ViveProofs.Libraries.BTree
