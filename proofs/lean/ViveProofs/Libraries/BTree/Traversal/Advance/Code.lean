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
   .step (.bin .sub 9 (.reg 8) (.lit 9)) 8 8,
   .step (.load 4 0 (.reg 9)) 9 1,
   .step (.cmp .eq (.reg 8) (.reg 7)) 10 12,
   .step (.set 2 (.reg 5)) 11 11,
   .jump 18,
   .step (.cmp .eq (.reg 3) (.lit 0)) 13 16,
   .step (.bin .add 10 (.reg 8) (.lit 1)) 14 14,
   .step (.store 1 (.reg 6) (.reg 10)) 15 1,
   .jump 18,
   .step (.bin .sub 11 (.reg 8) (.lit 1)) 17 17,
   .step (.store 1 (.reg 6) (.reg 11)) 18 1,
   .ret true,
   .step (.bin .add 12 (.reg 7) (.lit 1)) 20 20,
   .step (.bin .add 13 (.reg 12) (.reg 8)) 21 21,
   .step (.load 4 0 (.reg 13)) 22 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 23 30,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 24 24,
   .step (.load 14 0 (.reg 7)) 25 1,
   .step (.cmp .lt (.reg 8) (.reg 14)) 26 28,
   .step (.store 1 (.reg 6) (.reg 8)) 27 1,
   .jump 29,
   .step (.set 2 (.reg 5)) 29 29,
   .jump 35,
   .step (.cmp .eq (.reg 8) (.lit 0)) 34 31,
   .step (.bin .sub 15 (.reg 8) (.lit 1)) 32 32,
   .step (.store 1 (.reg 6) (.reg 15)) 33 1,
   .jump 35,
   .step (.set 2 (.reg 5)) 35 35,
   .step (.bin .add 17 (.reg 7) (.lit 10)) 36 36,
   .step (.bin .add 18 (.reg 17) (.reg 8)) 37 37,
   .step (.load 16 0 (.reg 18)) 38 1,
   .step (.call descend [] [0, 1, 2, 16, 3] []) 39 1,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) where
  descend : Target p
  body : Body q (code descend.name) 14
  next_ : Spine.Layout p descend.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 38
  return ⟨t,(← body? q (code t.name) 14).down,← Spine.inspect p t.proc⟩

def args (g : Region) (s : Tape) (k : Option Value) := #[ref g.v.table,s.path.slot,reg s.used,word g.r,k]
def base (g : Region) (s : Tape) (k : Option Value) (u : Bank) :=
  ((((u.set 0 (ref g.v.table)).set 1 s.path.slot).set 2 (reg s.used)).put 3 g.r).set 4 k

def state (x : Top g s) (a i : Nat) (u : Bank) :=
  let b := ((base g s (reg x.slot) u).set 5 (reg s.pop.used)).set 6 (reg (s.used-1))
  (b.set 7 (reg a)).set 8 (reg i)

def going (x : Top g s) (t : Tape) (u : Bank) :=
  ((base g t (reg x.slot) u).set 7 (reg x.addr)).set 8 (reg x.child)

def result (g : Region) (s : Tape) (i : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok = true ∧ fields = args g out (reg (g.v.slot i)) ∧ after = m ∧ g.Ready out (g.past i) ∧ g.Changed s out

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (x : Top g s) (m : Memory) (pc : Nat) (u : Bank) :=
  At p pol q 19 pc m u (result g s x.rank m)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  (w : Layout p q) {g : Region} {s : Tape} (x : Top g s)

include w

theorem finish (leaf : x.node.child 0 = 0) (t : Tape) (post : x.Pending t) (u : Bank) :
    PC p pol q x m 18 (base g t (reg x.slot) u) :=
  At.finish (w.body.site 18) (args g t (reg x.slot)) rfl
    ⟨t,rfl,rfl,rfl,show g.Ready t x.post from x.finish leaf ▸ post.ready,post.edit⟩

theorem descend (branch : x.node.child 0 ≠ 0) (t : Tape) (post : x.Pending t) (u : Bank) :
    PC p pol q x m 35 (going x t u) := by
  obtain ⟨_,out,ran,ready,edit⟩ := Spine.worker (m:=m) (pol:=pol) w.next_ g t (.inl (x.descend branch))
    post.ready (fun _ => post.space)
  refine At.bin (w.body.site 35) (add x.addr 10) rfl ?_
  refine At.bin (w.body.site 36) (add (x.addr+10) x.child) rfl ?_
  refine g.v.load (w.body.site 37) (x.node.links x.limit_) (show g.v.cell _ = x.node.child x.child from rfl) rfl rfl ?_
  refine At.call w.descend (w.body.site 38) (fun u => (u.set 1 out.path.slot).set 2 (reg out.used)) ran rfl
    (restore_pair rfl) ?_
  exact At.finish (w.body.site 39) (args g out (reg x.slot)) rfl
    ⟨out,rfl,rfl,rfl,show g.Ready out x.post from x.nextRank ▸ ready,post.edit.trans edit⟩

end Advance

end Traversal

end ViveProofs.Libraries.BTree
