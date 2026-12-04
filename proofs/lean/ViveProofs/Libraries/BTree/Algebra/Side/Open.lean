-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Key
import ViveProofs.Libraries.BTree.Cursor.Empty

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

namespace Open

def code (start_ empty_ : String) : List Instr :=
  [.step (.borrow 4 0 ⟨true,[0]⟩) 1 1,
   .step (.cmp .eq (.reg 1) (.lit 0)) 5 2,
   .step (.set 5 (.lit 0)) 3 3,
   .step (.call start_ [] [4, 5, 3] []) 4 10,
   .jump 6,
   .step (.call empty_ [] [4, 3] []) 6 12,
   .step (.pack 2 [3]) 7 7,
   .jump 14,
   .ret true,
   .ret false,
   .step (.endLoans [4]) 11 11,
   .jump 9,
   .step (.endLoans [4]) 13 13,
   .jump 9,
   .step (.endLoans [4]) 15 15,
   .jump 8]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  start_ : Target p
  empty_ : Target p
  body : Body q (code start_.name empty_.name) 3
  start_Job : Cursor.Open.Layout p start_.proc key false
  empty_Job : Cursor.Empty.Layout p empty_.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let start_ ← target p q 3
  let empty_ ← target p q 5
  let body ← body? q (code start_.name empty_.name) 3
  return ⟨start_,empty_,body.down,
    ← Cursor.Open.inspect p start_.proc key false,
    ← Cursor.Empty.inspect p empty_.proc⟩

def at_ (v : Arena) (on_ : Bool) := if on_ then 0 else v.n
def width (v : Arena) (on_ : Bool) (z : Nat) := if on_ then needed v z else 0
def args (v : Arena) (on_ : Bool) (out : Option Tape) := #[Shared.loan v,word (number on_),out.map (Side.value v (at_ v on_))]
def start (v : Arena) (b : Bool) := (Bank.empty.set 0 (Shared.loan v)).put 1 (number b)
def post (v : Arena) (k : Bool) (m : Memory) (pol : RunPolicy) (z : Nat) : Post :=
  fun ok vals mem =>
    ∃ d, ok = d.isSome ∧ vals = args v k d ∧ Acquired v 0 (at_ v k) pol (width v k z) m d mem

private theorem finish (g : Layout p q pr) (k : Bool) (d : Tape) (u : Bank)
    (got : Acquired v 0 (at_ v k) pol (width v k z) m (some d) mem) :
    At p pol q 6 6 mem ((((u.set 0 (Shared.loan v)).put 1 (number k)).set 3 (some (path v (at_ v k) d))).set 4 (ref v.object))
      (post v k m pol z) := by
  refine Records.pack (g.body.site 6) [path v (at_ v k) d] rfl (At.jump (g.body.site 7) ?_)
  refine At.clear (g.body.site 14) 4 rfl (At.jump (g.body.site 15) ?_)
  exact At.finish (g.body.site 8) (args v k (some d)) rfl ⟨_,rfl,rfl,got⟩

theorem worker (g : Layout p q pr) (h : Shape v z) (k : Bool) :
    ∃ n d mem, Returns p pol n (Machine.frame q (args v k none)) m d.isSome (args v k d) mem ∧
      Acquired v 0 (at_ v k) pol (width v k z) m d mem := by
  have proof : Produces p pol (Machine.frame q (args v k none)) m (post v k m pol z) := by
    refine Produces.start g.body (n:=6) (s:=start v k) ?_ rfl
    refine At.borrow (g.body.site 0) v.object rfl ?_
    refine At.advance (g.body.site 1) (ok:=!k) (t:=(start v k).set 4 (ref v.object)) (after:=m) (by cases k <;> rfl) ?_
    cases k
    · obtain ⟨_,a⟩ := Cursor.Empty.worker (m:=m) (pol:=pol) g.empty_Job v
      let d := Cursor.Empty.fresh_ m
      refine At.call g.empty_ (g.body.site 5) (·.set 3 (some (path v v.n d))) a rfl (by exact Nat.le_refl 2)
        (restore_set (by simp) rfl) ?_
      exact At.rebase (fun u => finish g false d u (Cursor.Empty.available v 0)) rfl
    · obtain ⟨_,a,mem,ran,got⟩ := Cursor.Open.start (m:=m) (pol:=pol) g.start_Job v 0 h
      refine At.write (g.body.site 2) 5 0 rfl ?_
      refine At.call g.start_ (g.body.site 3) (·.set 3 (a.map (path v 0))) ran rfl (by exact Nat.le_refl 3)
        (restore_set (by simp) rfl) ?_
      cases a with
      | none =>
        refine At.clear (g.body.site 10) 4 rfl (At.jump (g.body.site 11) ?_)
        exact At.finish (g.body.site 9) (args v true none) rfl ⟨_,rfl,rfl,got⟩
      | some d =>
        exact At.jump (g.body.site 4) (At.rebase (fun u => finish g true d u got) rfl)
  obtain ⟨n,_,_,mem,ran,d,rfl,rfl,got⟩ := proof
  exact ⟨n,d,mem,ran,got⟩

end Open

end Side

end Algebra

end ViveProofs.Libraries.BTree
