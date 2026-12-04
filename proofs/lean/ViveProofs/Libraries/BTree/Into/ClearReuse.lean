-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Reuse.Worker
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace ClearReuse

def code (open_ drain reuse : String) : List Instr :=
  [.step (.call open_ [] [0, 1] []) 1 4,
   .step (.call drain [] [1] []) 2 2,
   .step (.call reuse [] [1, 0] []) 3 1,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  first : Target p
  drain : Target p
  last : Target p
  body : Body q (code first.name drain.name last.name) 1
  start_ : Body first.proc Open.code 12
  items : Drain.Layout p drain.proc
  recycle : Body last.proc Reuse.code 12

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  let j ← target p q 1
  let e ← target p q 2
  return ⟨t,j,e,(← body? q (code t.name j.name e.name) 1).down,(← body? t.proc Open.code 12).down,
    ← Drain.inspect p j.proc,(← body? e.proc Reuse.code 12).down⟩

def end_ (v : Arena) := Drain.atEnd (whole v)
abbrev mem (v : Arena) (m : Memory) := Drain.releaseAll v (whole v) m

theorem worker (g : Layout p q) (fit : Fits v z) (sized : Reuse.sized v) :
    ∃ cost out, Returns p pol cost (Machine.frame q #[some v.object]) m true
      #[some (Reuse.image v out)] (mem v m) ∧ Consuming v out (end_ v) := by
  obtain ⟨_,first⟩ := Open.worker (p:=p) (m:=m) (pol:=pol) g.start_ v fit.path
  obtain ⟨_,out,next,ok⟩ := Drain.worker (pol:=pol) (m:=m) g.items fit Consuming.init
  obtain ⟨_,last⟩ := Reuse.worker (p:=p) (pol:=pol) (m:=mem v m) g.recycle fit sized ok
  let x := whole v
  let y := end_ v
  have no : ¬(Drain.atEnd (whole v)).live := Nat.lt_irrefl _
  simp only [Reuse.result,no,decide_false,↓reduceIte,Bool.not_false] at last
  let a := some (value v (begin_ v) x)
  let b := some (value v out y)
  let c := some (Reuse.image v out)
  have result : ∃ cost, Returns p pol cost (Machine.frame q #[some v.object]) m true #[c] (mem v m) := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
    refine At.call g.first (g.body.site 0) (fun u => (u.set 0 none).set 1 a) first rfl
      (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.call g.drain (g.body.site 1) (·.set 1 b) next rfl (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
    refine At.call g.last (g.body.site 2) (fun u => (u.set 1 none).set 0 c) last rfl
      (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    exact At.finish (g.body.site 3) #[c] rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨fuel,ran⟩ := result
  exact ⟨fuel,out,ran,ok⟩

end ClearReuse

end Into

end ViveProofs.Libraries.BTree
