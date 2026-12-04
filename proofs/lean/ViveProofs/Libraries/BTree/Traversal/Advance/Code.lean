-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Spine.Worker
import ViveProofs.Libraries.BTree.Traversal.Top

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Advance

def code (push descend : String) : List Instr :=
  [.step (.cmp .eq (.reg 2) (.lit 0)) 24 1,
   .step (.bin .sub 2 (.reg 2) (.lit 2)) 2 2,
   .step (.load 6 1 (.reg 2)) 3 24,
   .step (.bin .add 5 (.reg 2) (.lit 1)) 4 4,
   .step (.load 7 1 (.reg 5)) 5 24,
   .step (.bin .add 5 (.reg 6) (.lit 1)) 6 6,
   .step (.bin .add 5 (.reg 5) (.reg 7)) 7 7,
   .step (.load 4 0 (.reg 5)) 8 24,
   .step (.cmp .eq (.reg 3) (.lit 0)) 9 13,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 10 10,
   .step (.set 8 (.reg 7)) 11 11,
   .step (.load 9 0 (.reg 6)) 12 24,
   .step (.cmp .lt (.reg 7) (.reg 9)) 16 17,
   .step (.set 8 (.reg 7)) 14 14,
   .step (.cmp .eq (.reg 7) (.lit 0)) 17 15,
   .step (.bin .sub 7 (.reg 7) (.lit 1)) 16 16,
   .step (.call push [] [1, 2, 6, 7] []) 17 24,
   .step (.bin .add 5 (.reg 6) (.lit 10)) 18 18,
   .step (.load 10 0 (.reg 5)) 19 24,
   .step (.cmp .eq (.reg 10) (.lit 0)) 23 20,
   .step (.bin .add 5 (.reg 5) (.reg 8)) 21 21,
   .step (.load 10 0 (.reg 5)) 22 24,
   .step (.call descend [] [0, 1, 2, 10, 3] []) 23 24,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  push : Target p
  descend : Target p
  body : Body q (code push.name descend.name) 6
  place : Body push.proc Push.code 0
  next_ : Spine.Layout p descend.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 16
  let b ← target p q 22
  return ⟨a,b,(← body? q (code a.name b.name) 6).down,(← body? a.proc Push.code 0).down,← Spine.inspect p b.proc⟩

def args (g : Region) (s : Tape) (k : Option Value) := #[ref g.v.table,s.path.slot,reg s.used,word g.r,k]
def base (g : Region) (s : Tape) (k : Option Value) (u : Bank) :=
  ((((u.set 0 (ref g.v.table)).set 1 s.path.slot).set 2 (reg s.used)).put 3 g.r).set 4 k

def going (x : Top g s) (t : Tape) (u : Bank) :=
  ((base g t (reg x.slot) u).set 6 (reg x.addr)).set 8 (reg x.child)
def pending (x : Top g s) (u : Bank) := (going x s.pop u).set 7 (reg x.following)
def state (x : Top g s) (u : Bank) :=
  ((base g s.pop (reg x.slot) u).set 6 (reg x.addr)).set 7 (reg x.pos)

def result (g : Region) (s : Tape) (i : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok = true ∧ fields = args g out (reg (g.v.slot i)) ∧ after = m ∧ g.Ready out (g.past i) ∧ g.Changed s out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (x : Top g s) (m : Memory) (pc : Nat) (u : Bank) :=
  At p pol q 11 pc m u (result g s x.rank m)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  (w : Layout p q) {g : Region} {s : Tape} (x : Top g s)

include w

private theorem done (t : Tape) (ok : g.Ready t x.post) (edit : g.Changed s t) (u : Bank) :
    PC p pol q x m 23 (base g t (reg x.slot) u) :=
  At.finish (w.body.site 23) (args g t (reg x.slot)) rfl ⟨t,rfl,rfl,rfl,ok,edit⟩

theorem descend (t : Tape) (post : x.Pending t) (u : Bank) : PC p pol q x m 17 (going x t u) := by
  let ptr := x.addr+10
  have one : ptr < g.v.nodes.size := x.node.links (Nat.zero_le _)
  have first : g.v.cell ptr = x.node.child 0 := rfl
  refine At.compute (w.body.site 17) 5 (add x.addr 10) rfl ?_
  refine g.v.load (w.body.site 18) one first rfl rfl ?_
  refine testZero (w.body.site 19) (show x.node.child 0 < UInt64.size from g.v.nodes.sized _) rfl ?_ ?_
  · intro end_
    exact At.rebase (done w x t (x.finish end_ ▸ post.ready) post.edit) rfl
  · intro active
    let child := x.node.child x.child
    obtain ⟨_,out,ran,ready,edit⟩ := Spine.worker (m:=m) (pol:=pol) w.next_ g t (.inl (x.descend active)) post.ready (fun _ => post.space)
    refine At.compute (w.body.site 20) 5 (add ptr x.child) rfl ?_
    refine g.v.load (w.body.site 21) (x.node.links x.limit_) (show g.v.cell _ = child from rfl) rfl rfl ?_
    refine At.call w.descend (w.body.site 22) (fun u => (u.set 1 out.path.slot).set 2 (reg out.used)) ran rfl
      (by exact Nat.le_refl 5) (restore_pair (by simp) (by simp) rfl) ?_
    exact At.rebase (done w x out (x.nextRank ▸ ready) (post.edit.trans edit)) rfl

theorem push (keep : x.cont) (u : Bank) : PC p pol q x m 16 (pending x u) := by
  let t := s.pop.push x.addr x.following
  obtain ⟨_,ran⟩ := Push.worker (m:=m) (pol:=pol) (p:=p) w.place s.pop x.addr x.following x.ready.fits x.enough
  refine At.call w.push (w.body.site 16) (fun u => (u.set 1 t.path.slot).set 2 (reg t.used)) ran rfl
    (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
  exact At.rebase (descend w x t (x.push keep)) rfl

end Advance

end Traversal

end ViveProofs.Libraries.BTree
