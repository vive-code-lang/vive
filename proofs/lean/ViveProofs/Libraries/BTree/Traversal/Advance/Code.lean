-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Spine.Worker
import ViveProofs.Libraries.BTree.Traversal.Top

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Advance

def code (descend : String) : List Instr :=
  [.step (.cmp .eq (.reg 2) (.lit 0)) 1 2,
   .ret false,
   .step (.bin .sub 5 (.reg 2) (.lit 2)) 3 3,
   .step (.bin .sub 6 (.reg 2) (.lit 1)) 4 4,
   .step (.load 7 1 (.reg 5)) 5 1,
   .step (.load 8 1 (.reg 6)) 6 1,
   .step (.cmp .le (.lit 9) (.reg 8)) 7 19,
   .step (.cmp .eq (.reg 8) (.reg 7)) 8 10,
   .step (.set 2 (.reg 5)) 9 9,
   .jump 16,
   .step (.set 9 (.reg 6)) 11 11,
   .step (.cmp .eq (.reg 3) (.lit 0)) 12 14,
   .step (.bin .add 10 (.reg 8) (.lit 1)) 13 13,
   .jump 15,
   .step (.bin .sub 10 (.reg 8) (.lit 1)) 15 15,
   .step (.store 1 (.reg 6) (.reg 10)) 16 1,
   .step (.bin .sub 11 (.reg 8) (.lit 9)) 17 17,
   .step (.load 4 0 (.reg 11)) 18 1,
   .ret true,
   .step (.cmp .eq (.reg 8) (.lit 0)) 20 22,
   .step (.set 2 (.reg 5)) 21 21,
   .jump 24,
   .step (.bin .sub 12 (.reg 8) (.lit 1)) 23 23,
   .step (.store 1 (.reg 6) (.reg 12)) 24 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 25 27,
   .step (.bin .sub 13 (.reg 7) (.reg 8)) 26 26,
   .jump 28,
   .step (.bin .add 13 (.reg 7) (.reg 8)) 28 28,
   .step (.select .eq 15 (.reg 3) (.lit 0) (.lit 1) (.lit 0)) 29 29,
   .step (.bin .add 16 (.reg 13) (.reg 15)) 30 30,
   .step (.load 14 0 (.reg 16)) 31 1,
   .step (.call descend [] [0, 1, 2, 14, 3] []) 32 1,
   .step (.bin .sub 17 (.reg 13) (.lit 9)) 33 33,
   .step (.load 4 0 (.reg 17)) 34 1,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) where
  descend : Target p
  body : Body q (code descend.name) 13
  next_ : Spine.Layout p descend.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 31
  return ⟨t,(← body? q (code t.name) 13).down,← Spine.inspect p t.proc⟩

def args (g : Region) (s : Tape) (k : Option Value) := #[ref g.v.table,s.path.slot,reg s.used,word g.r,k]
def base (g : Region) (s : Tape) (u : Bank) :=
  ((((u.set 0 (ref g.v.table)).set 1 s.path.slot).set 2 (reg s.used)).put 3 g.r).set 4 none

def state (x : Top g s) (t : Tape) (u : Bank) :=
  let b := ((base g t u).set 5 (reg s.pop.used)).set 6 (reg (s.used-1))
  (b.set 7 (reg (frameHead x.node g.r))).set 8 (reg (frameKey x.node g.r x.pos))

def result (g : Region) (s : Tape) (i : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok = true ∧ fields = args g out (reg (g.v.slot i)) ∧ after = m ∧ g.Ready out (g.past i) ∧ g.Changed s out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (x : Top g s) (m : Memory) (pc : Nat) (u : Bank) :=
  At p pol q 18 pc m u (result g s x.rank m)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  (w : Layout p q) {g : Region} {s : Tape} (x : Top g s)

theorem encoded (x : Top g s) : 9 ≤ frameKey x.node g.r x.pos ↔ x.node.child 0 = 0 := by
  have := x.node.width
  have := x.live
  unfold frameKey
  split <;> (try split) <;> omega

private theorem decode (x : Top g s) :
    (x.addr+10+x.pos).toUInt64 - 9 = (x.addr+1+x.pos).toUInt64 := by
  rw [show x.addr+10+x.pos = (x.addr+1+x.pos)+9 by omega]
  simp

include w

theorem finish (leaf : x.node.child 0 = 0) (t : Tape) (post : x.Pending t) (u : Bank) :
    PC p pol q x m 16 (state x t u) := by
  simp only [state,frameKey,leaf,↓reduceIte]
  refine At.bin (w.body.site 16) (decode x) rfl ?_
  refine g.v.load (w.body.site 17) x.value.inside x.value.equal rfl rfl ?_
  exact At.finish (w.body.site 18) (args g t (reg x.slot)) rfl
    ⟨t,rfl,rfl,rfl,show g.Ready t x.post from x.finish leaf ▸ post.ready,post.edit⟩

theorem descend (branch : x.node.child 0 ≠ 0) (t : Tape) (post : x.Pending t) (u : Bank) :
    PC p pol q x m 24 (state x t u) := by
  obtain ⟨_,out,ran,ready,edit⟩ := Spine.worker (m:=m) (pol:=pol) w.next_ g t (.inl (x.descend branch))
    post.ready (fun _ => post.space)
  let pos := x.addr+10+x.pos
  let last := frameHead x.node g.r
  let count := frameKey x.node g.r x.pos
  have load (b : Bank) : PC p pol q x m 28 ((state x t b).set 13 (reg pos)) := by
    have address : pos+(if g.r=0 then 1 else 0) = x.addr+10+x.child := by
      by_cases r : g.r=0 <;> simp [pos,Top.child,child,r,Nat.add_assoc]
    refine Resident.choose (w.body.site 28) (x:=g.r) (v:=0) (i:=1) (j:=0) rfl rfl rfl rfl ?_
    refine At.bin (w.body.site 29) ((add _ _).trans (congrArg Nat.toUInt64 address)) rfl ?_
    refine g.v.load (w.body.site 30) (x.node.links x.limit_) (show g.v.cell _ = x.node.child x.child from rfl) rfl rfl ?_
    refine At.call w.descend (w.body.site 31) (fun u => (u.set 1 out.path.slot).set 2 (reg out.used)) ran rfl
      (restore_pair rfl) ?_
    refine At.bin (w.body.site 32) (decode x) rfl ?_
    refine g.v.load (w.body.site 33) x.value.inside x.value.equal rfl rfl ?_
    exact At.finish (w.body.site 34) (args g out (reg x.slot)) rfl
      ⟨out,rfl,rfl,rfl,show g.Ready out x.post from x.nextRank ▸ ready,post.edit.trans edit⟩
  refine At.zero (w.body.site 24) g.r rfl ?_ ?_
  · intro front
    have eq : last = pos+count := by
      have := x.live
      simp only [last,pos,count,frameKey,frameHead,branch,front,↓reduceIte]
      omega
    have sub_ : last.toUInt64 - count.toUInt64 = pos.toUInt64 := by rw [eq]; simp
    refine At.bin (w.body.site 25) sub_ rfl (At.jump (w.body.site 26) ?_)
    exact At.rebase load rfl
  · intro back
    have eq : last + count = pos := by simp [last,count,pos,frameKey,frameHead,branch,back]
    refine At.bin (w.body.site 27) ((add last count).trans (congrArg Nat.toUInt64 eq)) rfl ?_
    exact At.rebase load rfl

end Advance

end Traversal

end ViveProofs.Libraries.BTree
