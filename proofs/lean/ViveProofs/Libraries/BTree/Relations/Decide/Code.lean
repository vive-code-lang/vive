-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Probe.Worker
import ViveProofs.Libraries.BTree.Relations.Merge.Worker
import ViveProofs.Libraries.Resident.Transfers
import ViveProofs.Libraries.BTree.Relations.Boundary.Worker
import ViveProofs.Libraries.BTree.Length.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Decide

def code (count bounds probe merge : String) : List Instr :=
  [.step (.borrow 4 0 ⟨true,[0]⟩) 1 1,
   .step (.borrow 5 1 ⟨true,[0]⟩) 2 2,
   .step (.call count [] [4, 6] []) 3 3,
   .step (.call count [] [5, 7] []) 4 4,
   .step (.cmp .lt (.reg 7) (.reg 6)) 5 8,
   .step (.cmp .eq (.reg 2) (.lit 1)) 31 8,
   .step (.scalar 3 (.boolSet false)) 7 7,
   .ret true,
   .step (.cmp .eq (.reg 6) (.lit 0)) 32 9,
   .step (.cmp .eq (.reg 7) (.lit 0)) 33 12,
   .step (.scalar 3 (.boolSet true)) 11 11,
   .ret true,
   .step (.call bounds [] [4, 5, 2, 8] []) 13 34,
   .step (.cmp .eq (.reg 8) (.lit 2)) 16 35,
   .step (Scan.bitTest 3 8 true) 15 15,
   .ret true,
   .step (.cmp .lt (.reg 7) (.reg 6)) 36 22,
   .step (.set 9 (.reg 6)) 18 18,
   .step (.set 6 (.reg 7)) 19 19,
   .step (.set 7 (.reg 9)) 20 20,
   .step (.borrow 4 1 ⟨true,[0]⟩) 21 21,
   .step (.borrow 5 0 ⟨true,[0]⟩) 22 22,
   .step (.bin .shr 10 (.reg 7) (.lit 4)) 23 23,
   .step (.cmp .le (.reg 6) (.reg 10)) 24 27,
   .step (.call probe [] [4, 5, 2, 11] []) 37 38,
   .step (.move 11 3) 26 26,
   .ret true,
   .step (.call merge [] [4, 5, 2, 12] []) 39 40,
   .step (.move 12 3) 29 29,
   .ret true,
   .ret false,
   .step (.endLoans [4,5]) 6 6,
   .step (.endLoans [4,5]) 10 10,
   .step (.endLoans [4,5]) 10 10,
   .step (.endLoans [4,5]) 30 30,
   .step (.endLoans [4,5]) 14 14,
   .step (.endLoans [4,5]) 17 17,
   .step (.endLoans [4,5]) 25 25,
   .step (.endLoans [4,5]) 30 30,
   .step (.endLoans [4,5]) 28 28,
   .step (.endLoans [4,5]) 30 30]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  count : Target p
  bounds : Target p
  probe : Target p
  merge : Target p
  body : Body q (code count.name bounds.name probe.name merge.name) 9
  countJob : Body count.proc Length.code 1
  boundsJob : Boundary.Layout p bounds.proc key
  probeJob : Probe.Layout p probe.proc key
  mergeJob : Merge.Layout p merge.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let count ← target p q 2
  let bounds ← target p q 12
  let probe ← target p q 24
  let merge ← target p q 27
  let body ← body? q (code count.name bounds.name probe.name merge.name) 9
  return ⟨count,bounds,probe,merge,body.down,
    (← body? count.proc Length.code 1).down,
    ← Boundary.inspect p bounds.proc key,
    ← Probe.inspect p probe.proc key,
    ← Merge.inspect p merge.proc key⟩

def args (t : Trees) (w : Bool) (ans : Option Bool) := #[ref t.a.set,ref t.b.set,word (number w),wordOf ans]
def base (t : Trees) (w : Bool) (s : Bank) := (((s.set 0 (ref t.a.set)).set 1 (ref t.b.set)).put 2 (number w)).set 3 none
def ordered (t u : Trees) (w : Bool) (s : Bank) :=
  let heads := ((base t w s).set 4 (ref u.a.object)).set 5 (ref u.b.object)
  ((((heads.set 6 (reg u.a.n)).set 7 (reg u.b.n)).set 11 none).set 12 none)
def bank (t : Trees) (w : Bool) (s : Bank) := (ordered t t w s).set 8 none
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
  At p pol q 13 pc m s (post t w pol m)

theorem picked (res : answer (t.holds w 0 0) b) (plan : Plan t w []) : valid t w pol mem (some b) mem :=
  ⟨decided_some res,[],plan,.done⟩

theorem erase (site : q.code[pc]? = some (.step (.endLoans [4,5]) a b))
    (step : runOp pol (packed 13 s) mem (.endLoans [4,5]) = .ok ⟨true,packed 13 (clear s),mem⟩)
    (next_ : At p pol q 13 a mem (clear s) P) : At p pol q 13 pc mem s P :=
  At.advance site step next_

end Decide

end Relations

end ViveProofs.Libraries.BTree
