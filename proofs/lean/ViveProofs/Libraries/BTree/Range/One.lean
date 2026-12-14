-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Receipts

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace One

def frontSlots (b : Bool) := if b then [0,8,4,5] else [0,1,2,8,4,5]
def backSlots (b : Bool) := if b then [0,1,2,9,6,7] else [0,9,6,7]
def index (b : Bool) := if b then 7 else 5
def code (a z : String) (b : Bool) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.set 9 (.lit 1)) 2 2,
   .step (.call a [] (frontSlots b) []) 3 9,
   .step (.call z [] (backSlots b) []) 4 8,
   .step (.cmp .eq (.reg (index b)) (.lit 0)) 5 6,
   .step (.set (index (!b)) (.lit 0)) 6 6,
   .step (.pack 3 [4,6,5,7]) 7 7,
   .ret true,
   .step (.drop 4) 9 9,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (b : Bool) where
  target : Target p
  end_ : Target p
  body : Body q (code target.name end_.name b) 6
  lower : Cursor.Open.Body_ p target.proc key (!b)
  upper : Cursor.Open.Body_ p end_.proc key b

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (b : Bool) : Option (Layout p q key b) := do
  let t ← target p q 2
  let j ← target p q 3
  return ⟨t,j,(← body? q (code t.name j.name b) 6).down,
    ← Cursor.Open.read p t.proc key (!b),← Cursor.Open.read p j.proc key b⟩

def low (a : Mark v) (b : Bool) := if b then none else some a
def high (a : Mark v) (b : Bool) := if b then some a else none
def args (a : Mark v) (x : Interval) (s : Option Paths) := #[ref v.object,ref a.needle,word a.strict,result v x s]
def bank (a : Mark v) (u : Bank) := (((u.set 0 (ref v.object)).set 1 (ref a.needle)).put 2 a.strict).set 3 none
def post (a : Mark v) (x : Interval) (pol : RunPolicy) (m : Memory) (n : Nat) : Post :=
  fun ok vals mem => ∃ s, ok = s.isSome ∧ vals = args a x s ∧ AcquiredBoth v x pol m n s mem

private abbrev edge (v : Arena) (x : Interval) (b : Bool) := handleAt v (dir b) (x.cut b)

/-- The other endpoint is an extremum, so exhaustion depends only on the bounded endpoint. -/
private theorem missing {a : Mark v} (cuts : Window (low a b) (high a b) x) :
    edge v x b = 0 ↔ ¬x.live := by
  cases b
  · have hi : x.hi = v.n := cuts.back
    by_cases live_ : x.lo < v.n <;> simp [edge,dir,Interval.cut,handleAt,visit,handle,Interval.live,hi,live_]
  · have lo : x.lo = 0 := cuts.front
    by_cases zero_ : x.hi = 0 <;> simp [edge,dir,Interval.cut,handleAt,visit,handle,Interval.live,lo,zero_]

private def frame (a : Mark v) (s : Paths) (l h : Nat) (u : Bank) :=
  ((((bank a u).set 4 (some s.front.value)).set 5 (reg l)).set 6 (some s.back.value)).set 7 (reg h)

private theorem publish {v : Arena} (g : Layout p q v.projection b) (a : Mark v) (s : Paths) (u : Bank)
    (cuts : Window (low a b) (high a b) x) (ok : P true (args a x (some s)) mem) :
    At p pol q 10 4 mem (frame a s (edge v x false) (edge v x true) u) P := by
  have pack_ (t : Bank) :
      At p pol q 10 6 mem (frame a s (ticket v x false) (ticket v x true) t) P := by
    let out := (((((bank a t).set 4 none).set 5 none).set 6 none).set 7 none).set 3 (some (image v x s))
    refine At.advance (g.body.site 6) (ok:=true) (t:=out) (after:=mem) rfl ?_
    exact At.finish (g.body.site 7) (args a x (some s)) rfl ok
  have fit : edge v x b < UInt64.size := handle_ok (by cases b; exact (Bound.low cuts.front); exact (Bound.low cuts.back))
  refine testZero (g.body.site 4) fit (by cases b <;> rfl) ?_ ?_
  · intro zero_
    have nil_ := (missing cuts).mp zero_
    have empty_ d : ticket v x d = 0 := by simp [ticket,Interval.pick,nil_]
    rw [empty_ false,empty_ true] at pack_
    refine At.set (g.body.site 5) 0 rfl ?_
    cases b <;> rw [zero_] <;> exact At.rebase pack_ rfl
  · intro nonzero
    have live_ : x.live := by
      by_cases active : x.live
      · exact active
      · exact (nonzero ((missing cuts).mpr active)).elim
    have occupied d : edge v x d = ticket v x d := held (Bound.low cuts.back) live_ d
    rw [occupied false,occupied true]
    exact pack_ u

theorem worker {v : Arena} (g : Layout p q v.projection b) (a : Mark v)
    (tree : Shape v z) (cuts : Window (low a b) (high a b) x) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (args a x none)) m s.isSome (args a x s) mem ∧
      AcquiredBoth v x pol m (needed v z) s mem := by
  let first_ : opening p g.target.proc v (low a b) := by cases b <;> exact g.lower
  let second : opening p g.end_.proc v (high a b) := by cases b <;> exact g.upper
  obtain ⟨_,out,mem,ran,start_⟩ := start (pol:=pol) (m:=m) v _ first_ tree cuts.front
  have proof : Produces p pol (Machine.frame q (args a x none)) m (post a x pol m (needed v z)) := by
    refine Produces.start g.body (n:=10) (s:=bank a Bank.empty) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 1 rfl ?_
    refine At.call g.target (g.body.site 2) (fun u => (u.set 4 (out.map Tape.value)).set 5 (stored v 0 x.lo out)) ran
      (by cases b <;> rfl)
      (restore_pair (by cases b <;> rfl) (by cases b <;> simp [frontSlots]) (by cases b <;> simp [frontSlots])) ?_
    cases out with
    | none => exact At.finish (g.body.site 9) (args a x none) rfl ⟨none,rfl,rfl,miss start_⟩
    | some t =>
      obtain ⟨_,back,after_,run_,ready⟩ := start (pol:=pol) (m:=mem) v _ second tree cuts.back
      refine At.call g.end_ (g.body.site 3) (fun u => (u.set 6 (back.map Tape.value)).set 7 (stored v 1 x.hi back)) run_
        (by cases b <;> rfl)
        (restore_pair (by cases b <;> rfl) (by cases b <;> simp [backSlots]) (by cases b <;> simp [backSlots])) ?_
      cases back with
      | none =>
        refine drop (g.body.site 8) t rfl ?_
        exact At.finish (g.body.site 9) (args a x none) rfl ⟨none,rfl,rfl,undo start_ ready⟩
      | some r =>
        exact At.rebase (fun u => publish g a ⟨t,r⟩ u cuts ⟨_,rfl,rfl,done_ start_ ready⟩) rfl
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩

end One

end Range

end ViveProofs.Libraries.BTree
