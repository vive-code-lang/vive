-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State
import ViveProofs.Libraries.BTree.Range.All
import ViveProofs.Libraries.BTree.Range.One
import ViveProofs.Libraries.BTree.Range.Both.Worker
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Open

inductive Limits (v : Arena)
  | all
  | one (a : Mark v)
  | both (l h : Mark v)

def Limits.vals (e : Limits v) (map out : Option Value) : Slots :=
  match e with
  | .all => #[map,out]
  | .one a => #[map,ref a.needle,word a.strict,out]
  | .both l h => #[map,ref l.needle,word l.strict,ref h.needle,word h.strict,out]

def Limits.width (e : Limits v) := (e.vals none none).size

private def start (e : Limits v) : Bank := fun i => ((e.vals (some v.object) none)[i]?).join

def own (e : Limits v) (x : Interval) (outside : Nat) : Option Paths → Slots
  | none => e.vals (some v.object) none
  | some t => e.vals none (some (iterator outside v x t))

private def shared (e : Limits v) (x : Interval) (s : Option Paths) :=
  e.vals (ref v.object) (Range.result v x s)

/-- The map and iterator occupy the first and last arguments. Each bound
between them contributes a key view and a strictness flag. The first two
locals hold the borrowed map and the returned shared range. -/
def callSlots (n : Nat) := n :: (List.range (n-2)).map Nat.succ ++ [n+1]

def code (n : Nat) (open_ length : String) : List Instr :=
  [.step (.borrow n 0 ⟨false,[]⟩) 1 1,
   .step (.call open_ [] (callSlots n) []) 2 8,
   .step (.unpack (n+1) [n+2,n+3,n+4,n+5]) 3 3,
   .step (.call length [] [n,n+6] []) 9 9,
   .step (.pack (n+7) [n+2,n+3,n+4,n+5]) 5 5,
   .step (.pack (n-1) [0,n+7,n+6]) 6 6,
   .ret true,.ret false,
   .step (.endLoans [n]) 7 7,
   .step (.endLoans [n]) 4 4]

structure Wrapper (p : Checked) (q : CheckedProc) (n : Nat) (job : CheckedProc → Type) where
  range : Target p
  length : Target p
  body : Body q (code n range.name length.name) 8
  open_ : job range.proc
  count : Body length.proc Length.code 1

def inspectWith (p : Checked) (q : CheckedProc) (n : Nat) (read : ∀ t, Option (job t)) : Option (Wrapper p q n job) := do
  let a ← target p q 1
  let b ← target p q 3
  return ⟨a,b,(← body? q (code n a.name b.name) 8).down,← read a.proc,(← body? b.proc Length.code 1).down⟩

abbrev Layout (p : Checked) (q : CheckedProc) := Wrapper p q 2 (Range.All.Layout p)
def inspect (p : Checked) (q : CheckedProc) := inspectWith p q 2 (Range.All.inspect p)

/-- All six constructors borrow the map, preserve the bound views and
transfer exactly the acquired paths. Only the successful call moves the map. -/
private theorem lift (e : Limits v) (g : Wrapper p q e.width job) (sum : x.length + outside = v.n)
    (ran : Returns p pol fuel (Machine.frame g.range.proc (shared e x none)) m s.isSome (shared e x s) mem) :
    ∃ cost, Returns p pol cost (Machine.frame q (own e x outside none)) m s.isSome (own e x outside s) mem := by
  let n := e.width
  apply Produces.returns
  refine Produces.start g.body (n:=n+8) (s:=start e) ?_ (by cases e <;> rfl)
  refine At.borrow (g.body.site 0) v.object (by cases e <;> rfl) ?_
  refine At.call g.range (g.body.site 1) (·.set (n+1) (Range.result v x s)) ran (by cases e <;> rfl)
    (restore_set (by cases e <;> rfl) (by simp [callSlots,n])) ?_
  cases s with
  | none =>
    refine At.clear (g.body.site 8) n (by cases e <;> rfl) ?_
    exact At.finish (g.body.site 7) (own e x outside none) (by cases e <;> rfl) ⟨rfl,rfl,rfl⟩
  | some t =>
    obtain ⟨_,count⟩ := Length.count (p:=p) (m:=mem) (pol:=pol) g.count v
    refine Records.unpack (g.body.site 2) (pathFields v x t) (by cases e <;> rfl) ?_
    refine At.call g.length (g.body.site 3) (·.set (n+6) (reg v.n)) count (by cases e <;> rfl)
      (restore_set (by cases e <;> rfl) (by simp [n])) ?_
    refine At.clear (g.body.site 9) n (by cases e <;> rfl) ?_
    refine Records.pack (g.body.site 4) (pathFields v x t) (by cases e <;> rfl) ?_
    refine Records.pack (g.body.site 5) (fields outside v.object v x t) (by unfold fields; rw [sum]; cases e <;> rfl) ?_
    exact At.finish (g.body.site 6) (own e x outside (some t)) (by cases e <;> rfl) ⟨rfl,rfl,rfl⟩

def args (v : Arena) := own (.all (v:=v)) (All.whole v) 0
def post (v : Arena) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args v s ∧ AcquiredBoth v (All.whole v) pol m n s mem

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (args v none)) m s.isSome (args v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,mem,ran,grant⟩ := Range.All.worker (m:=m) (pol:=pol) g.open_ tree
  obtain ⟨cost,done_⟩ := lift .all g (x:=All.whole v) (outside:=0) rfl ran
  exact ⟨cost,s,mem,done_,grant⟩

def bounded (e : Limits v) (x : Interval) := own e x (v.n - x.length)

private theorem total (w : Window (v:=v) lo hi x) : x.length + (v.n - x.length) = v.n := by
  have top := Bound.low w.back
  unfold Interval.length
  omega

abbrev OneLayout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (b : Bool) :=
  Wrapper p q 4 (fun t => One.Layout p t key b)

def inspectOne (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (b : Bool) :=
  inspectWith p q 4 (fun t => One.inspect p t key b)

theorem one {v : Arena} (g : OneLayout p q v.projection b) (a : Mark v)
    (tree : Shape v z) (w : Window (One.low a b) (One.high a b) x) :
    ∃ cost t mem, Returns p pol cost (Machine.frame q (bounded (.one a) x none)) m
      t.isSome (bounded (.one a) x t) mem ∧ AcquiredBoth v x pol m (needed v z) t mem := by
  obtain ⟨_,t,mem,ran,receipt⟩ := One.worker (m:=m) (pol:=pol) g.open_ a tree w
  obtain ⟨n,done_⟩ := lift (.one a) g (total w) ran
  exact ⟨n,t,mem,done_,receipt⟩

abbrev BothLayout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  Wrapper p q 6 (fun t => Both.Layout p t key)

def inspectBoth (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) :=
  inspectWith p q 6 (fun t => Both.inspect p t key)

theorem both {v : Arena} (g : BothLayout p q v.projection) (l h : Mark v)
    (tree : Shape v z) (w : Window (some l) (some h) x) :
    ∃ cost t mem, Returns p pol cost (Machine.frame q (bounded (.both l h) x none)) m
      t.isSome (bounded (.both l h) x t) mem ∧ Both.Receipt l h x pol m (needed v z) t mem := by
  obtain ⟨_,t,mem,ran,receipt⟩ := Both.worker (m:=m) (pol:=pol) g.open_ tree w
  obtain ⟨n,done_⟩ := lift (.both l h) g (total w) ran
  exact ⟨n,t,mem,done_,receipt⟩

end Open

end Mutable

end ViveProofs.Libraries.BTree
