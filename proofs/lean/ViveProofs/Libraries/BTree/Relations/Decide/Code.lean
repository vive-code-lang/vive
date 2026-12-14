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
   .step (.call count [] [4, 6] []) 3 3,
   .step (.call count [] [5, 7] []) 4 4,
   .step (.cmp .eq (.reg 6) (.lit 0)) 25 7,
   .step (.set 3 (.lit 1)) 6 6,
   .ret true,
   .step (.cmp .eq (.reg 7) (.lit 0)) 26 11,
   .step (.select .eq 8 (.reg 2) (.lit 0) (.lit 1) (.lit 0)) 9 9,
   .step (.set 3 (.reg 8)) 10 10,
   .ret true,
   .step (.cmp .lt (.reg 7) (.reg 6)) 12 15,
   .step (.cmp .eq (.reg 2) (.lit 1)) 27 15,
   .step (.set 3 (.lit 0)) 14 14,
   .ret true,
   .step (.call bounds [] [4, 5, 2, 9] []) 16 28,
   .step (.cmp .eq (.reg 9) (.lit 2)) 19 29,
   .step (.set 3 (.reg 9)) 18 18,
   .ret true,
   .step (.cmp .lt (.reg 7) (.reg 6)) 20 22,
   .step (.call choose [] [5, 4, 7, 6, 2, 3] []) 30 31,
   .jump 23,
   .step (.call choose [] [4, 5, 6, 7, 2, 3] []) 32 33,
   .ret true,
   .ret false,
   .step (.endLoans [4, 5]) 5 5,
   .step (.endLoans [4, 5]) 8 8,
   .step (.endLoans [4, 5]) 13 13,
   .step (.endLoans [4, 5]) 24 24,
   .step (.endLoans [4, 5]) 17 17,
   .step (.endLoans [4, 5]) 21 21,
   .step (.endLoans [4, 5]) 24 24,
   .step (.endLoans [4, 5]) 23 23,
   .step (.endLoans [4, 5]) 24 24]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  count : Target p
  bounds : Target p
  choose : Target p
  body : Body q (code count.name bounds.name choose.name) 6
  countJob : Body count.proc Length.code 1
  boundsJob : Boundary.Layout p bounds.proc key
  chooseJob : Scan.Layout p choose.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let count ← target p q 2
  let bounds ← target p q 15
  let choose ← target p q 20
  let body ← body? q (code count.name bounds.name choose.name) 6
  return ⟨count,bounds,choose,body.down,
    (← body? count.proc Length.code 1).down,
    ← Boundary.inspect p bounds.proc key,
    ← Scan.inspect p choose.proc key⟩

def args (t : Trees) (w : Bool) (ans : Option Bool) := #[ref t.a.set,ref t.b.set,word (number w),wordOf ans]
def base (t : Trees) (w : Bool) (s : Bank) := (((s.set 0 (ref t.a.set)).set 1 (ref t.b.set)).put 2 (number w)).set 3 none
def maps (t : Trees) (w : Bool) (s : Bank) := ((base t w s).set 4 (ref t.a.object)).set 5 (ref t.b.object)
def bank (t : Trees) (w : Bool) (s : Bank) := (((maps t w s).set 6 (reg t.a.n)).set 7 (reg t.b.n)).set 9 none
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
  At p pol q 10 pc m s (post t w pol m)

theorem picked (res : answer (t.holds w 0 0) b) (plan : Plan t w []) : valid t w pol mem (some b) mem :=
  ⟨decided_some res,[],plan,.done⟩

theorem erase (site : q.code[pc]? = some (.step (.endLoans [4,5]) a b))
    (step : runOp pol (packed 10 s) mem (.endLoans [4,5]) = .ok ⟨true,packed 10 (clear s),mem⟩)
    (next_ : At p pol q 10 a mem (clear s) P) : At p pol q 10 pc mem s P :=
  At.advance site step next_

end Decide

end Relations

end ViveProofs.Libraries.BTree
