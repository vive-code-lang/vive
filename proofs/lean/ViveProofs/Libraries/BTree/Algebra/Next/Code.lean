-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.State
import ViveProofs.Libraries.BTree.Algebra.Stream.Worker
import ViveProofs.Libraries.BTree.Algebra.Skew.Worker
import ViveProofs.Libraries.BTree.Edge.Set

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def code (merge probe first last skip take : String) : List Instr :=
  [.step (.unpack 2 [4, 5, 6, 7, 8]) 1 1,
   .step (.cmp .lt (.reg 6) (.lit 4)) 2 3,
   .step (.call merge [] [0, 1, 4, 5, 6, 7, 8, 3] []) 25 27,
   .step (.cmp .eq (.reg 6) (.lit 4)) 4 6,
   .step (.set 9 (.lit 1)) 5 5,
   .step (.call probe [] [0, 1, 4, 9, 7, 3] []) 25 27,
   .step (.cmp .eq (.reg 6) (.lit 5)) 7 9,
   .step (.set 9 (.lit 1)) 8 8,
   .step (.call probe [] [1, 0, 5, 9, 8, 3] []) 25 27,
   .step (.cmp .eq (.reg 6) (.lit 6)) 10 12,
   .step (.set 9 (.lit 0)) 11 11,
   .step (.call probe [] [0, 1, 4, 9, 7, 3] []) 25 27,
   .step (.cmp .eq (.reg 6) (.lit 7)) 27 13,
   .step (.cmp .eq (.reg 6) (.lit 8)) 14 15,
   .step (.call first [] [0, 3] []) 24 27,
   .step (.cmp .eq (.reg 6) (.lit 9)) 16 17,
   .step (.call last [] [0, 3] []) 24 27,
   .step (.cmp .eq (.reg 6) (.lit 11)) 18 21,
   .step (.call skip [] [0, 4, 7] []) 19 27,
   .step (.set 6 (.lit 10)) 20 20,
   .jump 23,
   .step (.cmp .eq (.reg 6) (.lit 12)) 22 23,
   .step (.cmp .lt (.lit 1) (.reg 7)) 23 27,
   .step (.call take [] [0, 4, 7, 3] []) 25 27,
   .step (.set 6 (.lit 7)) 25 25,
   .step (.pack 2 [4, 5, 6, 7, 8]) 26 26,
   .ret true,
   .step (.set 6 (.lit 7)) 28 28,
   .step (.pack 2 [4, 5, 6, 7, 8]) 29 29,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  merge : Target p
  probe : Target p
  first : Target p
  last : Target p
  skip : Target p
  take : Target p
  body : Body q (code merge.name probe.name first.name last.name skip.name take.name) 6
  mergeJob : Stream.Layout p merge.proc key
  probeJob : Skew.Layout p probe.proc key
  firstJob : Edge.Set.Layout p first.proc false
  lastJob : Edge.Set.Layout p last.proc true
  skipJob : Side.Skip.Layout p skip.proc
  takeJob : Side.Take.Layout p take.proc

private def inspectTargets (q : CheckedProc) (key : StructuralKeys.Plan)
    (merge probe first last skip take : Target p) : Option (Layout p q key) := do
  let body ← body? q (code merge.name probe.name first.name last.name skip.name take.name) 6
  return ⟨merge,probe,first,last,skip,take,body.down,
    ← Stream.inspect p merge.proc key,
    ← Skew.inspect p probe.proc key,
    ← Edge.Set.inspect p first.proc false,
    ← Edge.Set.inspect p last.proc true,
    ← Side.Skip.inspect p skip.proc,
    ← Side.Take.inspect p take.proc⟩

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let merge ← target p q 2
  let probe ← target p q 5
  let first ← target p q 14
  let last ← target p q 16
  let skip ← target p q 18
  let take ← target p q 23
  inspectTargets q key merge probe first last skip take

abbrev args (t : Trees) (c : State) (o : Option Origin) := Algebra.args t c (Algebra.output t o)

def bank (t : Trees) (c : State) (o : Option Origin) (s : Bank) :=
  let a := (((s.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 none).set 3 (Algebra.output t o)
  let b := (a.set 4 (some (c.a.value t.a))).set 5 (some (c.b.value t.b))
  ((b.put 6 c.mode.word).set 7 (reg c.a.n)).set 8 (reg c.b.n)

def post (t : Trees) (c : State) (m : Memory) : Post := fun ok vals mem =>
  ∃ d o, ok = o.isSome ∧ vals = args t d o ∧ m = mem ∧ Update t c d o

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (c : State) (k : Nat) (s : Bank) :=
  At p pol q 10 k m (bank t c none s) (post t c m)

def stopped (s : State) := {s with mode:=.done}

def fields (t : Trees) (s : State) := [s.a.value t.a,s.b.value t.b,.word s.mode.word,.word s.a.n.toUInt64,.word s.b.n.toUInt64]

theorem finish {t : Trees} {c : State} (g : Layout p q pr) (d : State) (out : Option Origin)
    (ok : Good t d) (same : c.same d) (effect : Effect t (c.report t) (d.report t) out) (s : Bank) :
    At p pol q 10 (if out.isSome then 25 else 27) m (bank t d out s) (post t c m) := by
  cases out with
  | none =>
    refine At.write (g.body.site 27) 6 7 rfl ?_
    refine Records.pack (g.body.site 28) (fields t (stopped d)) rfl ?_
    exact At.finish (g.body.site 29) (args t (stopped d) none) rfl
      ⟨stopped d,none,rfl,rfl,rfl,Good.done ok.ca ok.cb,same,effect,fun _ => rfl⟩
  | some v =>
    refine Records.pack (g.body.site 25) (fields t d) rfl ?_
    exact At.finish (g.body.site 26) (args t d (some v)) rfl
      ⟨d,some v,rfl,rfl,rfl,ok,same,effect,by simp⟩

theorem restore_five (a : i ∈ args_) (b : j ∈ args_) (c : k ∈ args_) (d : l ∈ args_) (e : n ∈ args_)
    (received : (args_.map fun t => (packed width_ (((((Bank.set s i v).set j w).set k x).set l y).set n z))[t]!).toArray = out) :
    restoreArgs (moveArgs (packed width_ s) args_) args_ out = packed width_ (((((Bank.set s i v).set j w).set k x).set l y).set n z) :=
  restore_bank received fun p miss => by
    have one : i ≠ p := fun e => miss (e ▸ a)
    have two : j ≠ p := fun e => miss (e ▸ b)
    have three : k ≠ p := fun e => miss (e ▸ c)
    have four : l ≠ p := fun e => miss (e ▸ d)
    have five : n ≠ p := fun eq => miss (eq ▸ e)
    simp [Bank.set,one,two,three,four,five]

def pair (t : Trees) (k : Kind) (i j : Nat) (a b : Tape) := State.mk (.merge k) (active t.a i a) (active t.b j b)

theorem merge (t : Trees) (g : Layout p q t.a.projection) (k : Kind) (ha : Prepared t.a 0 a i) (hb : Prepared t.b 0 b j) :
    PC p q pol m t (pair t k i j a b) 2 s := by
  obtain ⟨_,l,r,u,v,out,ran,ca,cb,same,other,effect⟩ := Stream.worker (m:=m) (pol:=pol) t k g.mergeJob ha hb
  let next := pair t k l r u v
  have ready : Good t next := ⟨Arm.good ca,Arm.good cb,fun _=>rfl,fun _=>rfl,True.intro⟩
  refine At.call g.merge (g.body.site 2) (fun z =>
      let sides := (z.set 4 (Side.own t.a l u)).set 5 (Side.own t.b r v)
      ((sides.set 7 (reg next.a.n)).set 8 (reg next.b.n)).set 3 (Algebra.output t out)) ran rfl
    (by exact Nat.le_refl 8) (restore_five (by simp) (by simp) (by simp) (by simp) (by simp) rfl) ?_
  exact At.rebase (finish (c:=pair t k i j a b) g next out ready ⟨same,other⟩ effect) rfl

end Next

end Algebra

end ViveProofs.Libraries.BTree
