-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Cursor.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

namespace Empty

open Resident.Stable.Scratch (fresh size_fresh)
open Resident.KeySort.Planning (identity)

def blank : List Instr :=
  [.step (.alloc 1 (.lit 0)) 1 4,
   .step (.set 2 (.lit 0)) 2 2,
   .step (.pack 0 [1, 2]) 3 3,
   .ret true,
   .ret false]

def code (target : String) : List Instr :=
  [.step (.call target [] [2] []) 1 5,
   .step (.set 3 (.lit 0)) 2 2,
   .step (.set 4 (.lit 0)) 3 3,
   .step (.pack 1 [2, 3, 4]) 4 4,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  body : Body q (code target.name) 3
  callee : Body target.proc blank 2

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  return ⟨t,(← body? q (code t.name) 3).down,(← body? t.proc blank 2).down⟩

def fresh_ (m : Memory) : Tape := ⟨fresh m 0,0⟩

theorem side (g : Body q blank 2) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[none]) m true #[some (fresh_ m).value] (identity m) := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g (n:=3) (s:=Bank.empty) ?_ rfl
  refine Resident.KeySort.Planning.zero (g.site 0) rfl ?_
  refine At.write (g.site 1) 2 0 rfl ?_
  refine At.advance (g.site 2) (ok:=true) (t:=Bank.empty.set 0 (some (fresh_ m).value)) (after:=identity m) rfl ?_
  exact At.finish (g.site 3) #[some (fresh_ m).value] rfl ⟨rfl,rfl,rfl⟩

theorem available (v : Arena) (r : UInt64) : Acquired v r (limit v r) pol 0 m (some (fresh_ m)) (identity m) := by
  refine .available .empty (.refl _) ⟨?_,?_⟩
  · unfold limit rest; split <;> omega
  · simp only [after,end_visit,Option.map_none,Option.getD_none]
    exact Current.empty (by simp [size_fresh,UInt64.size])

theorem catalog (v : Arena) (t : Tape) : image v 0 v.n t = .record [t.value,.word 0,.word 0] := by
  simp [image,handleAt,visit]

def args (v : Arena) (s : Option Value) := #[ref v.object,s]

theorem worker (g : Layout p q) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m true
      (args v (some (image v 0 v.n (fresh_ m)))) (identity m) := by
  rw [catalog]
  obtain ⟨_,ran⟩ := side (p:=p) (pol:=pol) (m:=m) g.callee
  let b := Bank.empty.set 0 (ref v.object)
  let out := some (Value.record [(fresh_ m).value,.word 0,.word 0])
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=5) (s:=b) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 2 (some (fresh_ m).value)) ran rfl
    (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 1) 3 0 rfl (At.write (g.body.site 2) 4 0 rfl ?_)
  refine At.advance (g.body.site 3) (ok:=true) (t:=b.set 1 out) (after:=identity m) rfl ?_
  exact At.finish (g.body.site 4) (args v out) rfl ⟨rfl,rfl,rfl⟩

end Empty

end Cursor

end ViveProofs.Libraries.BTree
