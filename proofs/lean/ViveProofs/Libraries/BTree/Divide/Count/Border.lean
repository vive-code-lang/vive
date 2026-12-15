-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Edges
import ViveProofs.Libraries.BTree.Divide.Count.Scan

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v} {r : Row}

def separators (r : Row) (i : Nat) (up : Bool) := if up then r.count-i else i
def start (i : Nat) (up : Bool) := if up then i+1 else 0
def stop (r : Row) (i : Nat) (up : Bool) := if up then r.count+1 else i
def below (v : Arena) (r : Row) (lo i : Nat) (up : Bool) := if up then v.n-(lo+r.stop i) else lo+r.start i

theorem accounted (low : i≤r.count) (inside : lo+r.slots.length≤v.n) (up : Bool) :
    border v lo r up + separators r i up + (mass r (stop r i up)-mass r (start i up))=below v r lo i up := by
  have := prefix_ low
  have := end_ low
  have := total r
  have := increasing r (show i+1≤r.count+1 by omega)
  have zero : mass r 0=0 := rfl
  cases up <;> simp only [border,separators,stop,start,below,Bool.false_eq_true,↓reduceIte] <;>omega

def marked (x : Entry.Needle v) (n : Nat) (up : Bool) (a len i : Nat) (s : Bank) :=
  (continue_ x n up a i s).set 12 (reg len)

theorem runEdges (g : Layout p q v.projection) (b : Block v.nodes a (h+1) r) (low : i≤r.count)
    (inside : lo+r.slots.length≤v.n)
    (next : Runs p pol q m x 45 (continue_ x (below v r lo i up) up a i)) :
    Runs p pol q m x 28 (marked x (border v lo r up+separators r i up) up a r.count i) := by
  have bound : stop r i up ≤ r.count+1 := by unfold stop;split <;>omega
  have begin_ : start i up ≤ stop r i up := by cases up <;> simp [start,stop,low]
  rw [←accounted low inside up] at next
  have each := edges g b bound begin_ next
  intro frame
  cases up
  · refine At.test (g.body.site 28) true rfl ?_
    refine At.set (g.body.site 31) 0 rfl ?_
    refine At.test (g.body.site 32) true rfl ?_
    refine At.set (g.body.site 35) i.toUInt64 rfl ?_
    refine At.set (g.body.site 36) i.toUInt64 rfl ?_
    refine At.set (g.body.site 37) 0 rfl ?_
    exact At.rebase each rfl
  refine At.test (g.body.site 28) false rfl ?_
  refine At.bin (g.body.site 29) (add i 1) rfl ?_
  refine At.jump (g.body.site 30) ?_
  refine At.test (g.body.site 32) false rfl ?_
  refine At.bin (g.body.site 33) (add r.count 1) rfl ?_
  refine At.jump (g.body.site 34) ?_
  refine At.set (g.body.site 36) (r.count+1).toUInt64 rfl ?_
  refine At.set (g.body.site 37) (i+1).toUInt64 rfl ?_
  exact At.rebase each rfl

end ViveProofs.Libraries.BTree.Divide.Count
