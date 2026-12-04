-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Receipts

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace All

def code (target : String) : List Instr :=
  [.step (.set 7 (.lit 0)) 1 1,
   .step (.call target [] [0, 7, 2, 4] []) 2 7,
   .step (.set 5 (.lit 1)) 3 3,
   .step (.call target [] [0, 5, 3, 6] []) 4 6,
   .step (.pack 1 [2, 3, 4, 6]) 5 5,
   .ret true,
   .step (.drop 2) 7 7,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  body : Body q (code target.name) 6
  start_ : Start.Layout p target.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code t.name) 6).down,← Start.inspect p t.proc⟩

abbrev whole (v : Arena) := Interval.mk 0 v.n
def args (v : Arena) (s : Option Paths) := #[ref v.object,result v (whole v) s]
def post (v : Arena) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args v s ∧ AcquiredBoth v (whole v) pol m n s mem

private theorem bound_ (v : Arena) (b : Bool) : handleAt v (dir b) (Start.position v (dir b)) = ticket v (whole v) b := by
  by_cases active : 0 < v.n
  · cases b
    · exact held (x:=whole v) (Nat.le_refl _) active false
    · exact held (x:=whole v) (Nat.le_refl _) active true
  · have zero : v.n = 0 := by omega
    cases b <;> simp [dir,Start.position,whole,first,handleAt,visit,ticket,Interval.pick,Interval.live,zero]

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (args v none)) m s.isSome (args v s) mem ∧
      AcquiredBoth v (whole v) pol m (needed v z) s mem := by
  let init := Bank.empty.set 0 (ref v.object)
  let a := handleAt v 0 0
  let b := handleAt v 1 v.n
  obtain ⟨_,front,mid,get,low⟩ := Start.worker (m:=m) (pol:=pol) g.start_ v 0 tree
  have proof : Produces p pol (Machine.frame q (args v none)) m (post v pol m (needed v z)) := by
    refine Produces.start g.body (n:=8) (s:=init) ?_ rfl
    refine At.write (g.body.site 0) 7 0 rfl ?_
    refine At.call g.target (g.body.site 1) (fun u => (u.set 2 (front.map Tape.value)).set 4 (stored v 0 0 front)) get rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    cases front with
    | none => exact At.finish (g.body.site 7) (args v none) rfl ⟨none,rfl,rfl,miss low⟩
    | some s =>
      obtain ⟨_,back,mem,run_,high⟩ := Start.worker (m:=mid) (pol:=pol) g.start_ v 1 tree
      refine At.write (g.body.site 2) 5 1 rfl ?_
      refine At.call g.target (g.body.site 3) (fun u => (u.set 3 (back.map Tape.value)).set 6 (stored v 1 v.n back)) run_ rfl
        (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
      cases back with
      | none =>
        refine drop (g.body.site 6) s rfl ?_
        exact At.finish (g.body.site 7) (args v none) rfl ⟨none,rfl,rfl,undo low high⟩
      | some t =>
        let pair := Paths.mk s t
        let val := Value.record [s.value,t.value,.word a.toUInt64,.word b.toUInt64]
        have shape : val = image v (whole v) pair := by
          have l : a = ticket v (whole v) false := bound_ v false
          have r : b = ticket v (whole v) true := bound_ v true
          simp [val,l,r,image,pair]
        refine At.advance (g.body.site 4) (ok:=true) (t:=(((init.put 7 0).put 5 1).set 1 (some val))) (after:=mem) rfl ?_
        refine At.finish (g.body.site 5) #[ref v.object,some val] rfl ⟨some pair,rfl,?_,done_ low high⟩
        rw [shape]; rfl
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩

end All

end Range

end ViveProofs.Libraries.BTree
