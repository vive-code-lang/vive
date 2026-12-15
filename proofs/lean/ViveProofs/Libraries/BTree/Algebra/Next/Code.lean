-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.State
import ViveProofs.Libraries.BTree.Algebra.Stream.Worker
import ViveProofs.Libraries.BTree.Algebra.Skew.Worker
import ViveProofs.Libraries.BTree.Edge.Map

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def code (merge probe edge skip take : String) : List Instr :=
  [.step (.set 13 (.lit 1)) 1 1,
   .step (.unpack 2 [4, 5, 6, 7, 8]) 2 2,
   .step (.set 9 (.reg 6)) 3 3,
   .step (.cmp .lt (.reg 6) (.lit 10)) 4 28,
   .step (.cmp .eq (.reg 6) (.lit 0)) 8 5,
   .step (.cmp .eq (.reg 6) (.lit 1)) 8 6,
   .step (.cmp .eq (.reg 6) (.lit 2)) 8 7,
   .step (.cmp .eq (.reg 6) (.lit 3)) 8 10,
   .step (.call merge [] [0, 1, 4, 5, 6, 7, 8, 3] []) 9 37,
   .jump 35,
   .step (.cmp .eq (.reg 6) (.lit 4)) 12 11,
   .step (.cmp .eq (.reg 6) (.lit 6)) 12 15,
   .step (.select .eq 10 (.reg 6) (.lit 4) (.lit 1) (.lit 0)) 13 13,
   .step (.call probe [] [0, 1, 4, 10, 7, 3] []) 14 37,
   .jump 35,
   .step (.cmp .eq (.reg 6) (.lit 5)) 16 18,
   .step (.call probe [] [1, 0, 5, 13, 8, 3] []) 17 37,
   .jump 35,
   .step (.cmp .eq (.reg 6) (.lit 7)) 19 21,
   .step (.pack 2 [4, 5, 6, 7, 8]) 20 20,
   .ret false,
   .step (.cmp .eq (.reg 6) (.lit 8)) 23 22,
   .step (.cmp .eq (.reg 6) (.lit 9)) 23 28,
   .step (.borrow 11 0 ⟨true,[0]⟩) 24 24,
   .step (.select .eq 12 (.reg 6) (.lit 9) (.lit 1) (.lit 0)) 25 25,
   .step (.call edge [] [11, 12, 3] []) 40 41,
   .step (.set 6 (.lit 7)) 27 27,
   .jump 35,
   .step (.cmp .eq (.reg 6) (.lit 11)) 29 31,
   .step (.call skip [] [0, 4, 7] []) 30 30,
   .step (.set 6 (.lit 10)) 31 31,
   .step (.cmp .eq (.reg 6) (.lit 12)) 32 33,
   .step (.cmp .lt (.lit 1) (.reg 7)) 33 37,
   .step (.call take [] [0, 4, 7, 3] []) 34 37,
   .jump 35,
   .step (.pack 2 [4, 5, 6, 7, 8]) 36 36,
   .ret true,
   .step (.set 6 (.lit 7)) 38 38,
   .step (.pack 2 [4, 5, 6, 7, 8]) 39 39,
   .ret false,
   .step (.endLoans [11]) 26 26,
   .step (.endLoans [11]) 37 37]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  merge : Target p
  probe : Target p
  edge : Target p
  skip : Target p
  take : Target p
  body : Body q (code merge.name probe.name edge.name skip.name take.name) 10
  mergeJob : Stream.Layout p merge.proc key
  probeJob : Skew.Layout p probe.proc key
  edgeJob : Edge.SelectKey.Layout p edge.proc
  skipJob : Side.Skip.Layout p skip.proc
  takeJob : Side.Take.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let merge ← target p q 8
  let probe ← target p q 13
  let edge ← target p q 25
  let skip ← target p q 29
  let take ← target p q 33
  let body ← body? q (code merge.name probe.name edge.name skip.name take.name) 10
  return ⟨merge,probe,edge,skip,take,body.down,
    ← Stream.inspect p merge.proc key,← Skew.inspect p probe.proc key,
    ← Edge.SelectKey.inspect p edge.proc,← Side.Skip.inspect p skip.proc,← Side.Take.inspect p take.proc⟩

abbrev args (t : Trees) (c : State) (o : Option Origin) := Algebra.args t c (Algebra.output t o)

def bank (t : Trees) (c : State) (o : Option Origin) (s : Bank) :=
  let s := s.put 13 1
  let a := (((s.set 0 (Shared.loan t.a)).set 1 (Shared.loan t.b)).set 2 none).set 3 (Algebra.output t o)
  let b := (a.set 4 (some (c.a.value t.a))).set 5 (some (c.b.value t.b))
  ((b.put 6 c.mode.word).set 7 (reg c.a.n)).set 8 (reg c.b.n)

def post (t : Trees) (c : State) (m : Memory) : Post := fun ok vals mem =>
  ∃ d o, ok = o.isSome ∧ vals = args t d o ∧ m = mem ∧ Update t c d o

abbrev PC (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (c : State) (k : Nat) (s : Bank) :=
  At p pol q 14 k m (bank t c none s) (post t c m)

def stopped (s : State) := {s with mode:=.done}

def fields (t : Trees) (s : State) := [s.a.value t.a,s.b.value t.b,.word s.mode.word,.word s.a.n.toUInt64,.word s.b.n.toUInt64]

theorem finish {t : Trees} {c : State} (g : Layout p q pr) (d : State) (out : Option Origin)
    (ok : Good t d) (same : c.same d) (effect : Effect t (c.report t) (d.report t) out) (s : Bank) :
    At p pol q 14 (if out.isSome then 35 else 37) m (bank t d out s) (post t c m) := by
  cases out with
  | none =>
    refine At.set (g.body.site 37) 7 rfl ?_
    refine Records.pack (g.body.site 38) (fields t (stopped d)) rfl ?_
    exact At.finish (g.body.site 39) (args t (stopped d) none) rfl
      ⟨stopped d,none,rfl,rfl,rfl,Good.done ok.ca ok.cb,same,effect,fun _ => rfl⟩
  | some v =>
    refine Records.pack (g.body.site 35) (fields t d) rfl ?_
    exact At.finish (g.body.site 36) (args t d (some v)) rfl
      ⟨d,some v,rfl,rfl,rfl,ok,same,effect,by simp⟩

theorem onSuccess {ok : Bool} (site : q.code[i]? = some (.jump 35)) (ready : At p pol q 14 (if ok then 35 else 37) m s P) :
    At p pol q 14 (if ok then i else 37) m s P := by
  cases ok
  · exact ready
  · exact At.jump site ready

theorem restore_five {out : Slots} {args_ : List Nat} {i j k l n width_ : Nat} {s : Bank} {v w x y z : Option Value}
    (received : gatherArgs (packed width_ (((((Bank.set s i v).set j w).set k x).set l y).set n z)) args_ = out)
    (a : i ∈ args_ := by simp) (b : j ∈ args_ := by simp) (c : k ∈ args_ := by simp)
    (d : l ∈ args_ := by simp) (e : n ∈ args_ := by simp) :
    Restoration (packed width_ s) args_ out (packed width_ (((((Bank.set s i v).set j w).set k x).set l y).set n z)) :=
  restore_bank received fun p miss => by
    simp only [Bank.set_away a miss,Bank.set_away b miss,Bank.set_away c miss,
      Bank.set_away d miss,Bank.set_away e miss]

def pair (t : Trees) (k : Kind) (i j : Nat) (a b : Tape) := State.mk (.merge k) (active t.a i a) (active t.b j b)

theorem merge (t : Trees) (g : Layout p q t.a.projection) (k : Kind) (ha : Prepared t.a 0 a i) (hb : Prepared t.b 0 b j) :
    PC p q pol m t (pair t k i j a b) 8 s := by
  obtain ⟨_,l,r,u,v,out,ran,ca,cb,same,other,effect⟩ := Stream.worker (m:=m) (pol:=pol) t k g.mergeJob ha hb
  let next := pair t k l r u v
  have ready : Good t next := ⟨Arm.good ca,Arm.good cb,fun _=>rfl,fun _=>rfl,True.intro⟩
  refine At.call g.merge (g.body.site 8) (fun z =>
      let sides := (z.set 4 (Side.own t.a l u)).set 5 (Side.own t.b r v)
      ((sides.set 7 (reg next.a.n)).set 8 (reg next.b.n)).set 3 (Algebra.output t out)) ran rfl
    (restore_five rfl) ?_
  refine onSuccess (g.body.site 9) ?_
  exact At.rebase (finish (c:=pair t k i j a b) g next out ready ⟨same,other⟩ effect) rfl

end Next

end Algebra

end ViveProofs.Libraries.BTree
