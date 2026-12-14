-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Tape
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Push

def code : List Instr :=
  [.step (.bin .add 8 (.reg 2) (.lit 9)) 1 1,
   .step (.select .eq 9 (.reg 5) (.lit 0) (.reg 3) (.lit 1)) 2 2,
   .step (.bin .add 7 (.reg 8) (.reg 9)) 3 3,
   .step (.bin .add 11 (.reg 2) (.lit 10)) 4 4,
   .step (.bin .add 10 (.reg 11) (.reg 6)) 5 5,
   .step (.cmp .eq (.reg 4) (.lit 0)) 10 6,
   .step (.cmp .eq (.reg 5) (.lit 0)) 7 9,
   .step (.bin .sub 10 (.reg 7) (.reg 10)) 8 8,
   .jump 10,
   .step (.set 10 (.reg 6)) 10 10,
   .step (.store 0 (.reg 1) (.reg 7)) 11 15,
   .step (.bin .add 1 (.reg 1) (.lit 1)) 12 12,
   .step (.store 0 (.reg 1) (.reg 10)) 13 15,
   .step (.bin .add 1 (.reg 1) (.lit 1)) 14 14,
   .ret true,
   .ret false]

abbrev Layout (q : CheckedProc) := Body q code 5

def inspect (q : CheckedProc) := body? q code 5

def args (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat) :=
  #[s.path.slot,reg s.used,reg a,reg t.count,reg (t.child 0),word r,reg i]

private def state (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat) (u : Bank) :=
  let base := ((u.set 0 s.path.slot).set 1 (reg s.used)).set 2 (reg a)
  (((base.set 3 (reg t.count)).set 4 (reg (t.child 0))).put 5 r).set 6 (reg i)

theorem worker (body : Layout q) (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat)
    (live : i < t.count) (fit : s.path.size < UInt64.size) (room : s.used+2 ≤ s.path.size) :
    ∃ cost, Returns p pol cost (Machine.frame q (args s t r i)) m true (args (s.push t r i) t r i) m := by
  let output := s.path.write s.used (frameHead t r)
  let done := Post.exact true (args (s.push t r i) t r i) m
  have save (u : Bank) : At p pol q 12 10 m
      (((state s t r i u).set 7 (reg (frameHead t r))).set 10 (reg (frameKey t r i))) done := by
    refine Indices.store (body.site 10) s.path (i:=s.used) (j:=frameHead t r) rfl rfl rfl (by omega) (by omega) ?_
    refine At.bin (body.site 11) (inc s.used) rfl ?_
    refine Indices.store (body.site 12) output (i:=s.used+1) (j:=frameKey t r i) rfl rfl rfl
      (by simp only [output,Indices.size_write]; omega) (by omega) ?_
    refine At.bin (body.site 13) (inc (s.used+1)) rfl ?_
    exact At.finish (body.site 14) (args (s.push t r i) t r i) rfl ⟨rfl,rfl,rfl⟩
  apply Produces.returns
  refine Produces.start body (n:=12) (s:=state s t r i Bank.empty) ?_ rfl
  refine At.bin (body.site 0) (add a 9) rfl ?_
  refine Resident.choose (body.site 1) (x:=r) (v:=0) (i:=t.count) (j:=1) rfl rfl rfl rfl ?_
  refine At.bin (body.site 2) (add (a+9) (if r=0 then t.count else 1)) rfl ?_
  refine At.bin (body.site 3) (add a 10) rfl ?_
  refine At.bin (body.site 4) (add (a+10) i) rfl ?_
  refine testZero (body.site 5) (i:=t.child 0) (v.nodes.sized _) rfl ?_ ?_
  · intro leaf
    simp only [frameKey,leaf,↓reduceIte] at save
    exact At.rebase save rfl
  · intro branch
    refine At.zero (body.site 6) r rfl ?_ ?_
    · intro front
      have eq : frameHead t r = frameKey t r i + (a+10+i) := by
        simp only [frameHead,frameKey,branch,front,↓reduceIte]
        omega
      have sub_ : (frameHead t r).toUInt64 - (a+10+i).toUInt64 = (frameKey t r i).toUInt64 := by rw [eq]; simp
      refine At.bin (body.site 7) sub_ rfl (At.jump (body.site 8) ?_)
      exact At.rebase save rfl
    · intro back
      refine At.set (body.site 9) i.toUInt64 rfl ?_
      rw [show frameKey t r i = i by simp [frameKey,branch,back]] at save
      exact At.rebase save rfl

theorem room {r : Region} {t : Tape} (h : r.Ready t pos) (space : Region.space r t z) (live : 0 < z) : t.used+2 ≤ t.path.size := by
  have := h.length
  unfold Region.space at space
  omega

end Push

end Traversal

end ViveProofs.Libraries.BTree
