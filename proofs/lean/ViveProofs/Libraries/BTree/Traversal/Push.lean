-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Tape
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Push

def code : List Instr :=
  [.step (.set 7 (.reg 2)) 1 1,
   .step (.set 8 (.reg 6)) 2 2,
   .step (.cmp .eq (.reg 4) (.lit 0)) 3 8,
   .step (.bin .add 9 (.reg 2) (.lit 10)) 4 4,
   .step (.bin .add 10 (.reg 2) (.lit 9)) 5 5,
   .step (.bin .add 7 (.reg 10) (.reg 3)) 6 6,
   .step (.select .eq 7 (.reg 5) (.lit 0) (.reg 7) (.reg 9)) 7 7,
   .step (.bin .add 8 (.reg 6) (.reg 9)) 8 8,
   .step (.store 0 (.reg 1) (.reg 7)) 9 13,
   .step (.bin .add 1 (.reg 1) (.lit 1)) 10 10,
   .step (.store 0 (.reg 1) (.reg 8)) 11 13,
   .step (.bin .add 1 (.reg 1) (.lit 1)) 12 12,
   .ret true,.ret false]

def args (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat) :=
  #[s.path.slot,reg s.used,reg a,reg t.count,reg (t.child 0),word r,reg i]

private def state (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat) (u : Bank) :=
  let base := ((u.set 0 s.path.slot).set 1 (reg s.used)).set 2 (reg a)
  (((base.set 3 (reg t.count)).set 4 (reg (t.child 0))).put 5 r).set 6 (reg i)

theorem worker (body : Body q code 4) (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat)
    (fit : s.path.size < UInt64.size) (room : s.used+2 ≤ s.path.size) :
    ∃ cost, Returns p pol cost (Machine.frame q (args s t r i)) m true (args (s.push t r i) t r i) m := by
  let output := s.path.write s.used (frameHead t r)
  let done := Post.exact true (args (s.push t r i) t r i) m
  have save (u : Bank) : At p pol q 11 8 m
      (((state s t r i u).set 7 (reg (frameHead t r))).set 8 (reg (frameKey t i))) done := by
    refine Indices.store (body.site 8) s.path (i:=s.used) (j:=frameHead t r) rfl rfl rfl (by omega) (by omega) ?_
    refine At.bin (body.site 9) (inc s.used) rfl ?_
    refine Indices.store (body.site 10) output (i:=s.used+1) (j:=frameKey t i) rfl rfl rfl
      (by simp only [output,Indices.size_write]; omega) (by omega) ?_
    refine At.bin (body.site 11) (inc (s.used+1)) rfl ?_
    exact At.finish (body.site 12) (args (s.push t r i) t r i) rfl ⟨rfl,rfl,rfl⟩
  apply Produces.returns
  refine Produces.start body (n:=11) (s:=state s t r i Bank.empty) ?_ rfl
  refine At.set (body.site 0) a.toUInt64 rfl ?_
  refine At.set (body.site 1) i.toUInt64 rfl ?_
  refine testZero (body.site 2) (i:=t.child 0) (v.nodes.sized _) rfl ?_ ?_
  · intro leaf
    refine At.bin (body.site 3) (add a 10) rfl ?_
    refine At.bin (body.site 4) (add a 9) rfl ?_
    refine At.bin (body.site 5) (add (a+9) t.count) rfl ?_
    refine Resident.choose (body.site 6) (x:=r) (v:=0) (i:=a+9+t.count) (j:=a+10) rfl rfl rfl rfl ?_
    refine At.bin (body.site 7) ((add i (a+10)).trans (congrArg Nat.toUInt64 (Nat.add_comm ..))) rfl ?_
    simp only [frameHead,frameKey,leaf,↓reduceIte] at save
    exact At.rebase save rfl
  · intro branch
    simp only [frameHead,frameKey,branch,↓reduceIte] at save
    exact At.rebase save rfl

theorem room {r : Region} {t : Tape} (h : r.Ready t pos) (space : Region.space r t z) (live : 0 < z) : t.used+2 ≤ t.path.size := by
  have := h.length
  unfold Region.space at space
  omega

end Push

end Traversal

end ViveProofs.Libraries.BTree
