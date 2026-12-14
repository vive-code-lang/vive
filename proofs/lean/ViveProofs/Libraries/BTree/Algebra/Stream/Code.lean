-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Head.Order
import ViveProofs.Libraries.BTree.Algebra.Progress
import ViveProofs.Libraries.BTree.Relations.Merge.Compare

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Stream

def code (head skip take : String) : List Instr :=
  [.step (.clear 8) 1 1,
   .step (.call head [] [0, 1, 2, 3, 8] []) 2 5,
   .step (.cmp .eq (.reg 8) (.lit 0)) 3 9,
   .step (.cmp .eq (.reg 4) (.lit 1)) 4 8,
   .step (.cmp .eq (.reg 6) (.lit 0)) 5 6,
   .ret false,
   .step (.call skip [] [0, 2, 5] []) 7 5,
   .jump 0,
   .jump 23,
   .step (.cmp .eq (.reg 8) (.lit 1)) 10 15,
   .step (.call skip [] [1, 3, 6] []) 11 5,
   .step (.cmp .lt (.lit 1) (.reg 4)) 12 14,
   .step (.call skip [] [0, 2, 5] []) 13 5,
   .jump 0,
   .jump 23,
   .step (.cmp .eq (.reg 4) (.lit 0)) 17 16,
   .step (.cmp .eq (.reg 4) (.lit 3)) 17 19,
   .step (.call take [] [1, 3, 6, 7] []) 18 5,
   .ret true,
   .step (.cmp .eq (.reg 5) (.lit 0)) 20 21,
   .ret false,
   .step (.call skip [] [1, 3, 6] []) 22 5,
   .jump 0,
   .step (.call take [] [0, 2, 5, 7] []) 24 5,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  head : Target p
  skip : Target p
  take : Target p
  body : Body q (code head.name skip.name take.name) 1
  headJob : Head.Layout p head.proc key
  skipJob : Side.Skip.Layout p skip.proc
  takeJob : Side.Take.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let head ← target p q 1
  let skip ← target p q 6
  let take ← target p q 17
  let body ← body? q (code head.name skip.name take.name) 1
  return ⟨head,skip,take,body.down,
    ← Head.inspect p head.proc key,
    ← Side.Skip.inspect p skip.proc,
    ← Side.Take.inspect p take.proc⟩

def args (t : Trees) (k : Kind) (i j : Nat) (a b : Tape) (out : Option Origin) :=
  #[Shared.loan t.a,Shared.loan t.b,Side.own t.a i a,Side.own t.b j b,word k.number,reg (count_ t.a i),reg (count_ t.b j),output t out]

def bank (t : Trees) (k : Kind) (i j : Nat) (a b : Tape) (s : Bank) :=
  let u := (((s.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 (Side.own t.a i a)).set 3 (Side.own t.b j b)
  (((u.put 4 k.number).set 5 (reg (count_ t.a i))).set 6 (reg (count_ t.b j))).set 7 none

abbrev use (t : Trees) (k : Kind) (i j : Nat) (a b : Tape) (tag : Option UInt64) (s : Bank) :=
  (bank t k i j a b s).set 8 (tag.map Value.word)

def result (t : Trees) (k : Kind) (src : Report) (a b : Tape) (i j : Nat) (l r : Tape) (out : Option Origin) :=
  Prepared t.a 0 l i ∧ Prepared t.b 0 r j ∧ a.path.Same l.path ∧ b.path.Same r.path ∧ Effect t src (pending t k i j) out

def post (t : Trees) (k : Kind) (src : Report) (a b : Tape) (m : Memory) : Post := fun ok vals final_ =>
  ∃ i j u v out, ok = out.isSome ∧ vals = args t k i j u v out ∧ final_=m ∧ result t k src a b i j u v out

def resume (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (k : Kind) (i j : Nat) :=
  ∀ (a b : Tape), Prepared t.a 0 a i → Prepared t.b 0 b j → ∀ tag s,
    At p pol q 9 0 m (use t k i j a b tag s) (post t k (pending t k i j) a b m)

def move (src dst : Report) (t : Trees) (k : Value) (emit : Bool) :=
  Visit t.a.order k emit src.members dst.members ∧ Weight src.bounds dst.bounds emit

theorem skip (h : move src dst t key false) (step : post t k dst l r m ok vals mem) (u : a.path.Same l.path) (v : b.path.Same r.path) :
    post t k src a b m ok vals mem := by
  obtain ⟨i,j,x,y,out,rfl,rfl,rfl,ha,hb,pa,pb,res⟩ := step
  exact ⟨i,j,x,y,out,rfl,rfl,rfl,ha,hb,u.trans pa,v.trans pb,Effect.skip h.1.omit_ h.2 res⟩

theorem sideR (same_ : b.path.Same r.path) (step : post t k src a r m ok vals mem) : post t k src a b m ok vals mem := by
  obtain ⟨i,j,x,y,out,rfl,rfl,rfl,ha,hb,pa,pb,res⟩ := step
  exact ⟨i,j,x,y,out,rfl,rfl,rfl,ha,hb,pa,same_.trans pb,res⟩

def Follow (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (k : Kind) (i j : Nat) :=
  (i<t.a.n → resume p q pol m t k (i+1) j) ∧ (j<t.b.n → resume p q pol m t k i (j+1)) ∧
    (i<t.a.n → j<t.b.n → resume p q pol m t k (i+1) (j+1))

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (k : Kind) (i j : Nat)
    (a b : Tape) (pc : Nat) (tag : Option UInt64) (s : Bank) :=
  At p pol q 9 pc m (use t k i j a b tag s) (post t k (pending t k i j) a b m)

theorem end_ (site : q.code[pc]? = some (.ret false)) (ca : Prepared t.a 0 a i) (cb : Prepared t.b 0 b j)
    (claim : (pending t k i j).members = nil) (lo : (pending t k i j).bounds.lo = 0) : PC p q pol m t k i j a b pc tag s :=
  At.finish site (args t k i j a b none) rfl ⟨i,j,a,b,none,rfl,rfl,rfl,ca,cb,.refl _,.refl _,claim,lo⟩

end Stream

end Algebra

end ViveProofs.Libraries.BTree
