-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Take
import ViveProofs.Libraries.BTree.Algebra.Ranks

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Head

def code (side rank : String) : List Instr :=
  [.step (.set 7 (.lit 0)) 1 1,
   .step (.call side [] [0, 2, 7, 5] []) 2 8,
   .step (.call side [] [1, 3, 7, 6] []) 3 12,
   .step (.set 4 (.lit 1)) 4 4,
   .step (.call rank [] [5, 6, 4] []) 14 14,
   .ret true,
   .step (.set 4 (.lit 3)) 7 7,
   .ret true,
   .step (.call side [] [1, 3, 7, 6] []) 16 11,
   .step (.set 4 (.lit 4)) 10 10,
   .ret true,
   .ret false,
   .step (.endLoans [5]) 13 13,
   .jump 6,
   .step (.endLoans [5, 6]) 15 15,
   .jump 5,
   .step (.endLoans [6]) 17 17,
   .jump 9]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  side : Target p
  rank : Target p
  body : Body q (code side.name rank.name) 3
  sideJob : Side.Key.Layout p side.proc
  rankJob : StructuralKeys.Related .order p rank.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let side ← target p q 1
  let rank ← target p q 4
  let body ← body? q (code side.name rank.name) 3
  return ⟨side,rank,body.down,
    ← Side.Key.inspect p side.proc,
    (← StructuralKeys.relate p rank.proc .order key).down⟩

inductive Result where | empty | left | right | less | same | more
  deriving DecidableEq

def Result.word (tag : Result) (u : UInt64) := match tag with
  | .empty => u
  | .left => 3
  | .right => 4
  | .less => 0
  | .same => 1
  | .more => 2

def Result.valid (t : Trees) (i j : Nat) : Result → Prop
  | .empty => t.a.n ≤ i ∧ t.b.n ≤ j
  | .left => i < t.a.n ∧ t.b.n ≤ j
  | .right => t.a.n ≤ i ∧ j < t.b.n
  | r => i < t.a.n ∧ j < t.b.n ∧ t.tieRank i j (r.word 0)

def args (t : Trees) (i j : Nat) (a b : Tape) (u : UInt64) :=
  #[Shared.loan t.a,Shared.loan t.b,Side.own t.a i a,Side.own t.b j b,word u]

def init (t : Trees) (i j : Nat) (a b : Tape) (u : UInt64) :=
  ((((Bank.empty.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (Side.own t.a i a)).set 3 (Side.own t.b j b)).put 4 u

def post (t : Trees) (i j : Nat) (a b : Tape) (u : UInt64) (m : Memory) : Post :=
  fun ok vals mem => ∃ r : Result, ok = (r != .empty) ∧ vals = args t i j a b (r.word u) ∧ m = mem ∧ r.valid t i j

private theorem peek (g : Side.Key.Layout p q) (h : Prepared v 0 s i) :
    ∃ cost, Returns p pol cost (Machine.frame q (Side.Key.args v i s false none)) m (decide (i < v.n))
      (Side.Key.args v i s false (if i < v.n then ref (v.key i) else none)) m := by
  by_cases lt : i < v.n <;> simpa [Side.key,visit,lt,member,ref] using Side.Key.peek (pol:=pol) (m:=m) g h

theorem worker (t : Trees) (g : Layout p q t.a.projection) (l : Prepared t.a 0 a i) (r : Prepared t.b 0 b j) (u : UInt64) :
    ∃ n choice, Returns p pol n (Machine.frame q (args t i j a b u)) m (choice != Result.empty)
      (args t i j a b (choice.word u)) m ∧ choice.valid t i j := by
  let x := if i < t.a.n then ref (t.a.key i) else none
  let y := if j < t.b.n then ref (t.b.key j) else none
  obtain ⟨_,left_⟩ := peek (pol:=pol) (m:=m) g.sideJob l
  obtain ⟨_,right_⟩ := peek (pol:=pol) (m:=m) g.sideJob r
  have proof : Produces p pol (Machine.frame q (args t i j a b u)) m (post t i j a b u m) := by
    refine Produces.start g.body (n:=8) (s:=init t i j a b u) ?_ rfl
    refine At.write (g.body.site 0) 7 0 rfl ?_
    refine At.call g.side (g.body.site 1) (·.set 5 x) left_ rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    by_cases hi : i < t.a.n
    · simp only [x,hi,decide_true,↓reduceIte]
      refine At.call g.side (g.body.site 2) (·.set 6 y) right_ rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
      by_cases hj : j < t.b.n
      · simp only [y,hj,decide_true,↓reduceIte]
        obtain ⟨_,tag,cmp,rank⟩ := g.rankJob pol m (t.a.key i) (t.b.key j) (t.a.valid _ hi) (by rw [t.order];exact t.b.valid _ hj)
        refine At.write (g.body.site 3) 4 1 rfl ?_
        refine At.call g.rank (g.body.site 4) (·.put 4 tag) cmp rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
        refine At.advance (g.body.site 14) (ok:=true) (t:=(init t i j a b tag).put 7 0) (after:=m) rfl (At.jump (g.body.site 15) ?_)
        refine At.finish (g.body.site 5) (args t i j a b tag) rfl ?_
        rcases rank.values with rfl|rfl|rfl
        · exact ⟨.less,rfl,rfl,rfl,hi,hj,rank⟩
        · exact ⟨.same,rfl,rfl,rfl,hi,hj,rank⟩
        · exact ⟨.more,rfl,rfl,rfl,hi,hj,rank⟩
      · simp only [y,hj,decide_false,Bool.false_eq_true,↓reduceIte]
        refine At.clear (g.body.site 12) 5 rfl (At.jump (g.body.site 13) ?_)
        refine At.write (g.body.site 6) 4 3 rfl ?_
        exact At.finish (g.body.site 7) (args t i j a b 3) rfl ⟨.left,rfl,rfl,rfl,hi,by omega⟩
    · simp only [x,hi,decide_false,Bool.false_eq_true,↓reduceIte]
      refine At.call g.side (g.body.site 8) (·.set 6 y) right_ rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
      by_cases hj : j < t.b.n
      · simp only [y,hj,decide_true,↓reduceIte]
        refine At.clear (g.body.site 16) 6 rfl (At.jump (g.body.site 17) ?_)
        refine At.write (g.body.site 9) 4 4 rfl ?_
        exact At.finish (g.body.site 10) (args t i j a b 4) rfl ⟨.right,rfl,rfl,rfl,by omega,hj⟩
      · simp only [y,hj,decide_false,Bool.false_eq_true,↓reduceIte]
        exact At.finish (g.body.site 11) (args t i j a b u) rfl ⟨.empty,rfl,rfl,rfl,by omega,by omega⟩
  obtain ⟨n,_,_,_,ran,choice,rfl,rfl,rfl,valid⟩ := proof
  exact ⟨n,choice,ran,valid⟩

end Head

end Algebra

end ViveProofs.Libraries.BTree
