-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Attach

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Build

def code (target attach : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.set 9 (.lit 1)) 2 2,
   .step (.borrow 7 0 ⟨false,[]⟩) 3 3,
   .step (.call target [] [7, 8, 2, 4] []) 4 10,
   .step (.call target [] [7, 9, 3, 5] []) 12 14,
   .step (.pack 6 [2, 3, 4, 5]) 6 6,
   .step (.call attach [] [0, 6, 1] []) 7 7,
   .ret true,
   .step (.drop 2) 9 9,
   .ret false,
   .step (.endLoans [7]) 11 11,
   .jump 9,
   .step (.endLoans [7]) 13 13,
   .jump 5,
   .step (.endLoans [7]) 15 15,
   .jump 8]

structure Layout (p : Checked) (q : CheckedProc) where
  side : Target p
  attach : Target p
  body : Body q (code side.name attach.name) 8
  sideJob : Start.Layout p side.proc
  attachJob : Attach.Layout p attach.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let side ← target p q 3
  let attach ← target p q 6
  let body ← body? q (code side.name attach.name) 8
  return ⟨side,attach,body.down,
    ← Start.inspect p side.proc,
    ← Attach.inspect p attach.proc⟩

abbrev whole := Range.All.whole
def args (v : Arena) : Option Paths → Slots
  | some s => #[none,some (iterator v (whole v) s)]
  | none => #[some v.object,none]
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
  let init := Bank.empty.set 0 (some v.object)
  let a := handleAt v 0 0
  let b := handleAt v 1 v.n
  obtain ⟨_,front,mid,get,low⟩ := Start.worker (m:=m) (pol:=pol) g.sideJob v 0 tree
  have proof : Produces p pol (Machine.frame q (args v none)) m (post v pol m (needed v z)) := by
    refine Produces.start g.body (n:=10) (s:=init) ?_ rfl
    refine At.write (g.body.site 0) 8 0 rfl ?_
    refine At.write (g.body.site 1) 9 1 rfl ?_
    refine At.borrow (g.body.site 2) v.object rfl ?_
    refine At.call g.side (g.body.site 3) (fun u => (u.set 2 (front.map Tape.value)).set 4 (stored v 0 0 front)) get rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    cases front with
    | none =>
      refine At.clear (g.body.site 10) 7 rfl (At.jump (g.body.site 11) ?_)
      exact At.finish (g.body.site 9) (args v none) rfl ⟨none,rfl,rfl,miss low⟩
    | some s =>
      obtain ⟨_,back,mem,run_,high⟩ := Start.worker (m:=mid) (pol:=pol) g.sideJob v 1 tree
      refine At.call g.side (g.body.site 4) (fun u => (u.set 3 (back.map Tape.value)).set 5 (stored v 1 v.n back)) run_ rfl
        (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
      cases back with
      | none =>
        refine At.clear (g.body.site 14) 7 rfl (At.jump (g.body.site 15) ?_)
        refine Range.drop (g.body.site 8) s rfl ?_
        exact At.finish (g.body.site 9) (args v none) rfl ⟨none,rfl,rfl,undo low high⟩
      | some t =>
        let pair := Paths.mk s t
        let val := Value.record [s.value,t.value,.word a.toUInt64,.word b.toUInt64]
        have shape : val = image v (whole v) pair := by
          have l : a = ticket v (whole v) false := bound_ v false
          have r : b = ticket v (whole v) true := bound_ v true
          simp [val,l,r,image,pair]
        obtain ⟨_,attach⟩ := Attach.worker (m:=mem) (pol:=pol) g.attachJob v val
        let new := Attach.output v val
        refine At.clear (g.body.site 12) 7 rfl (At.jump (g.body.site 13) ?_)
        refine Records.pack (g.body.site 5) [s.value,t.value,.word a.toUInt64,.word b.toUInt64] rfl ?_
        refine At.call g.attach (g.body.site 6) (fun u => ((u.set 0 none).set 6 none).set 1 (some new)) attach rfl
          (by exact Nat.le_refl 3) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
        refine At.finish (g.body.site 7) #[none,some new] rfl ⟨some pair,rfl,?_,done_ low high⟩
        unfold new; rw [shape]; rfl
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩


end Build

end Mutable

end ViveProofs.Libraries.BTree
