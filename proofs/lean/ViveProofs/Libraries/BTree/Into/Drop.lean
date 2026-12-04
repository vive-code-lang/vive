-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Drop

def code (drain free : String) : List Instr :=
  [.step (.call drain [] [0] []) 1 2,
   .step (.call free [] [0] []) 7 2,
   .step (.unpack 0 [1, 3, 2, 4, 5, 6, 7]) 3 3,
   .step (.drop 3) 4 4,
   .step (.drop 2) 5 5,
   .step (.drop 1) 6 6,
   .ret false,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) where
  drain : Target p
  free : Target p
  body : Body q (code drain.name free.name) 7
  all_ : Drain.Layout p drain.proc
  last : Body free.proc Empty.code 7

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  let u ← target p q 1
  return ⟨t,u,(← body? q (code t.name u.name) 7).down,← Drain.inspect p t.proc,(← body? u.proc Empty.code 7).down⟩

def finish (v : Arena) (x : Interval) (m : Memory) := Empty.dispose v (Drain.releaseAll v x m)

theorem worker (g : Layout p q) (fit : Fits v z) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (value v s x)]) m true #[none] (finish v x m) := by
  let mem := Drain.releaseAll v x m
  let y := Drain.atEnd x
  obtain ⟨_,out,ran,valid⟩ := Drain.worker (pol:=pol) (m:=m) g.all_ fit ok
  obtain ⟨_,last⟩ := Empty.worker (p:=p) (pol:=pol) (m:=mem) g.last valid
  have no : ¬(Drain.atEnd x).live := Nat.lt_irrefl _
  simp only [Empty.finish,Empty.result,no,decide_false,↓reduceIte,Bool.not_false] at last
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=8) (s:=Bank.empty.set 0 (some (value v s x))) ?_ rfl
  refine At.call g.drain (g.body.site 0) (·.set 0 (some (value v out y))) ran rfl
    (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  refine At.call g.free (g.body.site 1) (·.set 0 none) last rfl (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  exact At.finish (g.body.site 7) #[none] rfl ⟨rfl,rfl,rfl⟩

end Drop

end Into

end ViveProofs.Libraries.BTree
