-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Scan
import ViveProofs.Libraries.BTree.Relations.Boundary.Worker
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Decide

def code (count bounds choose : String) : List Instr :=
  [.step (.borrow 4 0 ⟨true,[0]⟩) 1 1,
   .step (.borrow 5 1 ⟨true,[0]⟩) 2 2,
   .step (.call count [] [4, 6] []) 3 23,
   .step (.call count [] [5, 7] []) 4 25,
   .step (.cmp .eq (.reg 6) (.lit 0)) 27 5,
   .step (.cmp .eq (.reg 7) (.lit 0)) 29 7,
   .step (.cmp .eq (.reg 2) (.lit 0)) 18 20,
   .step (.cmp .lt (.reg 7) (.reg 6)) 8 9,
   .step (.cmp .eq (.reg 2) (.lit 1)) 31 9,
   .step (.call bounds [] [4, 5, 2, 8] []) 10 33,
   .step (.cmp .eq (.reg 8) (.lit 2)) 13 35,
   .step (.set 3 (.reg 8)) 12 12,
   .jump 21,
   .step (.cmp .lt (.reg 7) (.reg 6)) 14 16,
   .step (.call choose [] [5, 4, 7, 6, 2, 3] []) 37 39,
   .jump 21,
   .step (.call choose [] [4, 5, 6, 7, 2, 3] []) 41 43,
   .jump 21,
   .step (.set 3 (.lit 1)) 19 19,
   .jump 21,
   .step (.set 3 (.lit 0)) 21 21,
   .ret true,
   .ret false,
   .step (.endLoans [4, 5]) 24 24,
   .jump 22,
   .step (.endLoans [4, 5]) 26 26,
   .jump 22,
   .step (.endLoans [4, 5]) 28 28,
   .jump 18,
   .step (.endLoans [4, 5]) 30 30,
   .jump 6,
   .step (.endLoans [4, 5]) 32 32,
   .jump 20,
   .step (.endLoans [4, 5]) 34 34,
   .jump 22,
   .step (.endLoans [4, 5]) 36 36,
   .jump 11,
   .step (.endLoans [4, 5]) 38 38,
   .jump 15,
   .step (.endLoans [4, 5]) 40 40,
   .jump 22,
   .step (.endLoans [4, 5]) 42 42,
   .jump 17,
   .step (.endLoans [4, 5]) 44 44,
   .jump 22]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  count : Target p
  bounds : Target p
  choose : Target p
  body : Body q (code count.name bounds.name choose.name) 5
  countJob : Length.Layout p count.proc
  boundsJob : Boundary.Layout p bounds.proc key
  chooseJob : Scan.Layout p choose.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let count ← target p q 2
  let bounds ← target p q 9
  let choose ← target p q 14
  let body ← body? q (code count.name bounds.name choose.name) 5
  return ⟨count,bounds,choose,body.down,
    ← Length.inspect p count.proc,
    ← Boundary.inspect p bounds.proc key,
    ← Scan.inspect p choose.proc key⟩

def args (t : Trees) (w : Bool) (ans : Option Bool) := #[ref t.a.set,ref t.b.set,word (number w),wordOf ans]
def base (t : Trees) (w : Bool) (s : Bank) := (((s.set 0 (ref t.a.set)).set 1 (ref t.b.set)).put 2 (number w)).set 3 none
def maps (t : Trees) (w : Bool) (s : Bank) := ((base t w s).set 4 (ref t.a.object)).set 5 (ref t.b.object)
def bank (t : Trees) (w : Bool) (s : Bank) := (((maps t w s).set 6 (reg t.a.n)).set 7 (reg t.b.n)).set 8 none
def clear (s : Bank) := (s.set 4 none).set 5 none

def smaller (t : Trees) := if t.b.n < t.a.n then t.flip else t
structure Active (t : Trees) (w : Bool) : Prop where
  l : 0 < t.a.n
  r : 0 < t.b.n
  size : t.b.n < t.a.n → w = false

inductive Plan (t : Trees) (w : Bool) : List Nat → Prop where
  | emptyL (l : t.a.n = 0) : Plan t w []
  | emptyR (r : t.b.n = 0) : Plan t w []
  | cardinality (tooMany : t.b.n < t.a.n) (subset : w = true) : Plan t w []
  | edge (available : Active t w) (settled : Boundary.cut t w (some v)) : Plan t w []
  | search (available : Active t w) (unsettled : Boundary.cut t w none) : Plan t w (Scan.widths (smaller t))

def valid (t : Trees) (w : Bool) (pol : RunPolicy) (m : Memory) (ans : Option Bool) (mem : Memory) :=
  decided (t.holds w 0 0) ans ∧ ∃ widths, Plan t w widths ∧ Bill pol m widths ans.isSome mem

def post (t : Trees) (w : Bool) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals mem => ∃ ans, ok = ans.isSome ∧ vals = args t w ans ∧ valid t w pol m ans mem

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (t : Trees) (w : Bool) (m : Memory) (pc : Nat) (s : Bank) :=
  At p pol q 9 pc m s (post t w pol m)

theorem picked (res : answer (t.holds w 0 0) b) (plan : Plan t w []) : valid t w pol mem (some b) mem :=
  ⟨decided_some res,[],plan,.done⟩

theorem immediate (g : Layout p q key) (out : answer (t.holds w 0 0) b) (h : Plan t w []) (s : Bank) :
    PC p pol q t w m (if b then 18 else 20) (base t w s) := by
  cases b
  · refine At.write (g.body.site 20) 3 0 rfl ?_
    exact At.finish (g.body.site 21) (args t w (some false)) rfl ⟨_,rfl,rfl,picked out h⟩
  · refine At.write (g.body.site 18) 3 1 rfl (At.jump (g.body.site 19) ?_)
    exact At.finish (g.body.site 21) (args t w (some true)) rfl ⟨_,rfl,rfl,picked out h⟩

theorem yes (g : Layout p q key) (ok : t.holds w 0 0) (h : Plan t w []) (s : Bank) :
    PC p pol q t w m 18 (base t w s) := immediate g (b:=true) ⟨fun _ => ok,fun _ => rfl⟩ h s

theorem no (g : Layout p q key) (bad : ¬t.holds w 0 0) (h : Plan t w []) (s : Bank) :
    PC p pol q t w m 20 (base t w s) := immediate g (b:=false) (by simp [answer,bad]) h s

theorem erase (site : q.code[pc]? = some (.step (.endLoans [4,5]) a b))
    (step : runOp pol (packed 9 s) mem (.endLoans [4,5]) = .ok ⟨true,packed 9 (clear s),mem⟩)
    (next_ : At p pol q 9 a mem (clear s) P) : At p pol q 9 pc mem s P :=
  At.advance site step next_

end Decide

end Relations

end ViveProofs.Libraries.BTree
