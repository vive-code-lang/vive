-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Empty

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

theorem dispose (site : q.code[pc]? = some (.step (.drop i) y z)) (x : Value)
    (read : liveAt (packed n s) i = .ok x)
    (next_ : At p pol q n y (release x m) (Bank.set s i none) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,read,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

namespace Drain

def code (target : String) : List Instr :=
  [.step (.call target [] [0, 1] []) 1 5,
   .step (.unpack 1 [2, 3]) 2 2,
   .step (.drop 2) 3 3,
   .step (.drop 3) 4 4,
   .jump 0,
   .ret true]

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  body : Body q (code target.name) 3
  reader : Reader.Layout p target.proc false

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  return ⟨t,(← body? q (code t.name) 3).down,← Reader.inspect p t.proc false⟩

/-- The library explicitly drops the key before the value
    of each resident, in increasing rank order. -/
def one (v : Arena) (i : Nat) (m : Memory) := release (v.value i) (release (v.key i) m)
def settle (v : Arena) (i : Nat) : Nat → Memory → Memory
  | 0, m => m
  | n+1, m => settle v (i+1) n (one v i m)

def releaseAll (v : Arena) (x : Interval) := settle v x.lo x.length
def atEnd (x : Interval) := Interval.mk x.hi x.hi
abbrev args (v : Arena) (s : Cursor) (x : Interval) := #[some (value v s x)]
def base (v : Arena) (s : Cursor) (x : Interval) := Bank.empty.set 0 (some (value v s x))
def post (v : Arena) (x : Interval) (m : Memory) : Post := fun ok vals mem =>
  ∃ out, ok = true ∧ vals = args v out (atEnd x) ∧ mem = releaseAll v x m ∧ Consuming v out (atEnd x)

theorem moved (ok : x.live) : post v (x.next false) (one v x.lo m) = post v x m := by
  have hx : 0 < x.length := by unfold Interval.length; unfold Interval.live at ok; omega
  have size : x.length = (x.next false).length+1 := by rw [Interval.length_next]; omega
  have count : releaseAll v x m = releaseAll v (x.next false) (one v x.lo m) := by
    unfold releaseAll
    rw [size,settle]
    simp [Interval.next,ok]
  unfold post
  rw [count]
  simp [Interval.next,ok,atEnd]

variable {p : Checked} {q : CheckedProc} {v : Arena} {pol : RunPolicy} (g : Layout p q) (fit : Fits v z)
include g fit

private theorem loop (x : Interval) (s : Cursor) (ok : Consuming v s x) (m : Memory) :
    At p pol q 4 0 m (base v s x) (post v x m) := by
  let y := x.next false
  let val := Step.output v x false
  obtain ⟨_,out,read_,next,_⟩ := Reader.worker (m:=m) (pol:=pol) g.reader fit ok
  refine At.call g.target (g.body.site 0) (fun a => (a.set 0 (some (value v out y))).set 1 val) read_ rfl
    (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
  by_cases live : x.live
  · rw [decide_eq_true live, show val = some (v.pair x.lo) by simp [val,Step.output,Interval.pick,Interval.rank,live]]
    refine Records.unpack (g.body.site 1) [v.key x.lo,v.value x.lo] rfl ?_
    refine dispose (g.body.site 2) (v.key x.lo) rfl ?_
    refine dispose (g.body.site 3) (v.value x.lo) rfl (At.jump (g.body.site 4) ?_)
    have ih := loop y out next (one v x.lo m)
    rw [moved live] at ih
    exact ih
  · have len := ok.items.lo
    have no : x.length = 0 := by unfold Interval.length; unfold Interval.live at live; omega
    have eq : y = atEnd x := by
      simp only [y,Interval.next,live,↓reduceIte]
      have same : x.lo = x.hi := by unfold Interval.live at live; omega
      cases x; cases same; rfl
    rw [decide_eq_false live]
    refine At.finish (g.body.site 5) (args v out y) rfl ⟨out,rfl,by rw [eq],by simp [releaseAll,no,settle],?_⟩
    rwa [←eq]
termination_by x.length
decreasing_by
  rw [Interval.length_next]
  unfold Interval.live at live
  unfold Interval.length
  omega

theorem worker (ok : Consuming v s x) : ∃ cost out, Returns p pol cost (Machine.frame q (args v s x)) m true
    (args v out (atEnd x)) (releaseAll v x m) ∧ Consuming v out (atEnd x) := by
  have proof : Produces p pol (Machine.frame q (args v s x)) m (post v x m) :=
    Produces.start g.body (loop g fit x s ok m) rfl
  obtain ⟨cost,_,_,_,ran,out,rfl,rfl,rfl,closed⟩ := proof
  exact ⟨cost,out,ran,closed⟩

end Drain

end Into

end ViveProofs.Libraries.BTree
