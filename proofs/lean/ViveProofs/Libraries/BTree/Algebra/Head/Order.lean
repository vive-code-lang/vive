-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Take
import ViveProofs.Libraries.BTree.Algebra.Ranks

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Head

def code (side rank : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.call side [] [0, 2, 8, 5] []) 2 8,
   .step (.call side [] [1, 3, 8, 6] []) 3 12,
   .step (.set 4 (.lit 1)) 4 4,
   .step (.call rank [] [5, 6, 4] []) 13 13,
   .ret true,
   .step (.set 4 (.lit 0)) 7 7,
   .ret true,
   .step (.call side [] [1, 3, 8, 7] []) 14 11,
   .step (.set 4 (.lit 2)) 10 10,
   .ret true,
   .ret false,
   .step (.endLoans [5]) 6 6,
   .step (.endLoans [5, 6]) 5 5,
   .step (.endLoans [7]) 9 9]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  side : Target p
  rank : Target p
  body : Body q (code side.name rank.name) 4
  sideJob : Side.Key.Layout p side.proc
  rankJob : StructuralKeys.Related .order p rank.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let side ← target p q 1
  let rank ← target p q 4
  let body ← body? q (code side.name rank.name) 4
  return ⟨side,rank,body.down,
    ← Side.Key.inspect p side.proc,
    (← StructuralKeys.relate p rank.proc .order key).down⟩

inductive Result where | empty | left | same | right
  deriving DecidableEq

def Result.word : Result → Option UInt64
  | .empty => none
  | .left => some 0
  | .same => some 1
  | .right => some 2

def Result.valid (t : Trees) (i j : Nat) : Result → Prop
  | .empty => t.a.n ≤ i ∧ t.b.n ≤ j
  | .left => i < t.a.n ∧ (t.tieRank i j 0 ∨ t.b.n ≤ j)
  | .same => i < t.a.n ∧ j < t.b.n ∧ t.tieRank i j 1
  | .right => j < t.b.n ∧ (t.tieRank i j 2 ∨ t.a.n ≤ i)

def args (t : Trees) (i j : Nat) (a b : Tape) (u : Option UInt64) :=
  #[Shared.loan t.a,Shared.loan t.b,Side.own t.a i a,Side.own t.b j b,u.map Value.word]

def init (t : Trees) (i j : Nat) (a b : Tape) (u : Option UInt64) :=
  ((((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (Side.own t.a i a)).set 3 (Side.own t.b j b)).set 4 (u.map Value.word)

def post (t : Trees) (i j : Nat) (a b : Tape) (m : Memory) : Post :=
  fun ok vals mem => ∃ r : Result, ok = (r != .empty) ∧ vals = args t i j a b r.word ∧ m = mem ∧ r.valid t i j

private theorem peek (g : Side.Key.Layout p q) (h : Prepared v 0 s i) :
    ∃ cost, Returns p pol cost (Machine.frame q (Side.Key.args v i s false none)) m (decide (i < v.n))
      (Side.Key.args v i s false (if i < v.n then ref (v.key i) else none)) m := by
  by_cases lt : i < v.n <;> simpa [Side.key,visit,lt,member,ref] using Side.Key.peek (pol:=pol) (m:=m) g h

theorem worker (t : Trees) (g : Layout p q t.a.projection) (l : Prepared t.a 0 a i) (r : Prepared t.b 0 b j) :
    ∃ n choice, Returns p pol n (Machine.frame q (args t i j a b none)) m (choice != Result.empty)
      (args t i j a b choice.word) m ∧ choice.valid t i j := by
  let x := if i < t.a.n then ref (t.a.key i) else none
  let y := if j < t.b.n then ref (t.b.key j) else none
  obtain ⟨_,left_⟩ := peek (pol:=pol) (m:=m) g.sideJob l
  obtain ⟨_,right_⟩ := peek (pol:=pol) (m:=m) g.sideJob r
  have proof : Produces p pol (Machine.frame q (args t i j a b none)) m (post t i j a b m) := by
    refine Produces.start g.body (n:=9) (s:=init t i j a b none) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.call g.side (g.body.site 1) (·.set 5 x) left_ rfl (restore_set rfl) ?_
    by_cases hi : i < t.a.n
    · simp only [x,hi,decide_true,↓reduceIte]
      refine At.call g.side (g.body.site 2) (·.set 6 y) right_ rfl (restore_set rfl) ?_
      by_cases hj : j < t.b.n
      · simp only [y,hj,decide_true,↓reduceIte]
        obtain ⟨_,tag,cmp,rank⟩ := g.rankJob pol m (t.a.key i) (t.b.key j) (t.a.valid _ hi) (by rw [t.order];exact t.b.valid _ hj)
        refine At.set (g.body.site 3) 1 rfl ?_
        refine At.call g.rank (g.body.site 4) (·.put 4 tag) cmp rfl (restore_set rfl) ?_
        refine At.advance (g.body.site 13) (ok:=true) (t:=(init t i j a b (some tag)).put 8 0) (after:=m) rfl ?_
        refine At.finish (g.body.site 5) (args t i j a b (some tag)) rfl ?_
        rcases rank.values with rfl|rfl|rfl
        · exact ⟨.left,rfl,rfl,rfl,hi,.inl rank⟩
        · exact ⟨.same,rfl,rfl,rfl,hi,hj,rank⟩
        · exact ⟨.right,rfl,rfl,rfl,hj,.inl rank⟩
      · simp only [y,hj,decide_false,Bool.false_eq_true,↓reduceIte]
        refine At.clear (g.body.site 12) 5 rfl ?_
        refine At.set (g.body.site 6) 0 rfl ?_
        exact At.finish (g.body.site 7) (args t i j a b (some 0)) rfl ⟨.left,rfl,rfl,rfl,hi,.inr (by omega)⟩
    · simp only [x,hi,decide_false,Bool.false_eq_true,↓reduceIte]
      refine At.call g.side (g.body.site 8) (·.set 7 y) right_ rfl (restore_set rfl) ?_
      by_cases hj : j < t.b.n
      · simp only [y,hj,decide_true,↓reduceIte]
        refine At.clear (g.body.site 14) 7 rfl ?_
        refine At.set (g.body.site 9) 2 rfl ?_
        exact At.finish (g.body.site 10) (args t i j a b (some 2)) rfl ⟨.right,rfl,rfl,rfl,hj,.inr (by omega)⟩
      · simp only [y,hj,decide_false,Bool.false_eq_true,↓reduceIte]
        exact At.finish (g.body.site 11) (args t i j a b none) rfl ⟨.empty,rfl,rfl,rfl,by omega,by omega⟩
  obtain ⟨n,_,_,_,ran,choice,rfl,rfl,rfl,valid⟩ := proof
  exact ⟨n,choice,ran,valid⟩

end Head

end Algebra

end ViveProofs.Libraries.BTree
