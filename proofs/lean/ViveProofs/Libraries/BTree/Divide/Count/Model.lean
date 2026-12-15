-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Code

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort Pages
variable {v : Arena}

def smaller (x : Entry.Needle v) := min (v.n-x.place) x.place
def high (x : Entry.Needle v) := decide (v.n=0 ∨ v.n-x.place<x.place)
def portion (x : Entry.Needle v) (up : Bool) := if up then v.n-x.place else x.place

theorem measured (x : Entry.Needle v) : smaller x=portion x (high x) := by
  have := x.cut.1
  unfold smaller portion high
  by_cases yes : v.n=0 ∨ v.n-x.place<x.place <;> simp [yes] <;> omega

namespace Count

def args (x : Entry.Needle v) := #[ref v.object,ref x.needle,none,none]
def result (x : Entry.Needle v) := #[ref v.object,ref x.needle,reg (smaller x),reg (high x).toNat]
def post (x : Entry.Needle v) (m : Memory) : Post :=
  fun ok ys after => ok=true ∧ ys=result x ∧ after=m

def input (x : Entry.Needle v) (b : Bank) :=
  ((((b.set 0 (ref v.object)).set 1 (ref x.needle)).set 2 none).set 3 none).set 4 (reg v.n)

def tally (x : Entry.Needle v) (n : Nat) (up : Bool) (b : Bank) :=
  ((input x b).set 10 (reg n)).set 11 (reg up.toNat)

def active (x : Entry.Needle v) (n : Nat) (up : Bool) (a : Nat) (b : Bank) :=
  let b := ((tally x n up b).set 6 (ref v.table)).set 7 (ref v.entries)
  (b.set 8 (reg v.root)).set 9 (reg a)

def page (x : Entry.Needle v) (n : Nat) (up : Bool) (a c i : Nat) (b : Bank) :=
  (((active x n up a b).set 12 (reg c)).set 13 (reg i)).set 15 (reg (c-i))

def border (v : Arena) (lo : Nat) (r : Row) (up : Bool) := if up then v.n-(lo+r.slots.length) else lo

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Entry.Needle v)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 32 pc m (patch s) (post x m)

theorem lt (site : q.code[pc]?=some (.step (.select .lt i a b (.lit 1) (.lit 0)) y z))
    (low : l<UInt64.size) (high : r<UInt64.size) (one : readArg (packed n s) a=.ok l.toUInt64)
    (two : readArg (packed n s) b=.ok r.toUInt64)
    (next : At p pol q n y m (s.set i (reg (decide (l<r)).toNat)) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp := Library.cmp_lt low high
  by_cases small : l<r <;> simp [runOp,one,two,cmp,small,bind,pure,Except.bind,Except.pure,packed_set,
    -Array.set!_eq_setIfInBounds] <;>rfl

end Count
end ViveProofs.Libraries.BTree.Divide
