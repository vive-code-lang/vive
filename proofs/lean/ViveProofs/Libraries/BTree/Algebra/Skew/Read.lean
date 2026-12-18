-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Take
import ViveProofs.Libraries.BTree.Algebra.Progress

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Skew

def code (take has : String) : List Instr :=
  [.step (.cmp .eq (.reg 4) (.lit 0)) 9 1,
   .step (.call take [] [0, 2, 4, 5] []) 2 9,
   .step (.clear 6) 3 3,
   .step (.call has [] [1, 5, 6] []) 4 9,
   .step (.scalar 7 (.wordOfBool 6)) 5 5,
   .step (.cmp .eq (.reg 7) (.reg 3)) 6 7,
   .ret true,
   .step (.drop 5) 8 8,
   .jump 0,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  take : Target p
  has : Target p
  body : Body q (code take.name has.name) 2
  takeJob : Side.Take.Layout p take.proc
  hasJob : Entry.Has.Set.Layout p has.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let take ← target p q 1
  let has ← target p q 3
  let body ← body? q (code take.name has.name) 2
  return ⟨take,has,body.down,
    ← Side.Take.inspect p take.proc,
    ← Entry.Has.Set.inspect p has.proc key⟩

def args (t : Trees) (w : Bool) (i : Nat) (s : Tape) (hit : Option Nat) :=
  #[Shared.loan t.a,Shared.loan t.b,Side.own t.a i s,word (number w),reg (count_ t.a i),member t.a.toStore hit]
def bank (t : Trees) (w : Bool) (i : Nat) (s : Tape) (u : Bank) :=
  let base := (((u.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (Side.own t.a i s)).put 3 (number w)
  (base.set 4 (reg (count_ t.a i))).set 5 none

def result (t : Trees) (w : Bool) (i : Nat) (a : Tape) (j : Nat) (b : Tape) (out : Option Nat) :=
  Prepared t.a 0 b j ∧ a.path.Same b.path ∧ Effect t (search t w i) (search t w j) (out.map Origin.left)

def post (t : Trees) (w : Bool) (i : Nat) (a : Tape) (m : Memory) : Post := fun ok vals mem =>
  ∃ j b hit, ok = hit.isSome ∧ vals = args t w j b hit ∧ m = mem ∧ result t w i a j b hit

theorem membership (t : Trees) (g : Entry.Has.Set.Layout p q t.a.projection) (live : t.leftIn i) :
    ∃ cost yes, Returns p pol cost (Machine.frame q #[Shared.loan t.b, ref (t.a.key i), none]) m true
      #[Shared.loan t.b, ref (t.a.key i), word (number yes)] m ∧ (yes = true ↔ t.appears i 0) := by
  obtain ⟨needle,eq,hit⟩ := Relations.Read.match_ t live
  have w : Entry.Has.Set.Layout p q t.b.projection := t.order ▸ g
  obtain ⟨cost,ran⟩ := Entry.Has.Set.worker (m:=m) (pol:=pol) w needle (Relations.checked t.right)
  rw [←eq]
  exact ⟨cost,needle.rank.isSome,ran,hit⟩

end Skew

end Algebra

end ViveProofs.Libraries.BTree
