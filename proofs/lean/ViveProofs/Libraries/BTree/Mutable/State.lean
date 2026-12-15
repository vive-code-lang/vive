-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.BTree.Range.Interval

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

variable {v : Arena} (live : i<v.n) (value : Value)

theorem links (t : Node v a l h) (h : Links t z) : Links (Replace.node live value t) z := by
  cases h with
  | leaf mark empty => exact .leaf mark empty
  | branch size filled kids => exact .branch size filled fun i hi => Replace.structure_ live value (kids i hi)

theorem stack (ok : Stack v r floor cap path used k) :
    Stack (Replace.tree v i live value) r floor cap path used k := by
  induction ok with
  | empty h => exact .empty h
  | frame t ht old room addr pos active ih =>
    exact .frame (Replace.node live value t) (links live value t ht) ih room addr pos active

theorem prepared (ok : Prepared v r t k) : Prepared (Replace.tree v i live value) r t k :=
  ⟨ok.bound,ok.ready.fits,ok.ready.length,stack live value ok.ready.stack⟩

theorem ready (ok : Ready v x s) : Ready (Replace.tree v i live value) x s :=
  ⟨ok.lower,ok.upper, fun lt => prepared live value (ok.front lt),fun lt => prepared live value (ok.back lt)⟩

/- The stored count includes the keys outside the initial window. They
remain in the map and are never visited by this iterator. -/
variable (outside : Nat)

def fields (tree : Value) (v : Arena) (x : Interval) (s : Paths) :=
  [tree,image v x s,Value.word (x.length+outside).toUInt64]

def iterator (v : Arena) (x : Interval) (s : Paths) := Value.record (fields outside v.object v x s)

def ticketFields (v : Arena) (x : Interval) (s : Paths) (i : Nat) :=
  fields outside (Replace.pending v i) v x s ++ [.word (v.slot i).toUInt64,v.key i]

def ticketOf (v : Arena) (x : Interval) (s : Paths) (i : Nat) := Value.record (ticketFields outside v x s i)

def nextOut (v : Arena) (x : Interval) (s : Paths) (b : Bool) (out : Paths) :=
  if x.live then #[none,some (ticketOf outside v (x.next b) out (x.rank b)),some (v.value (x.rank b))]
  else #[some (iterator outside v x s),none,none]

def args (v : Arena) (x : Interval) (s : Paths) : Array (Option Value) := #[some (iterator outside v x s),none,none]

def putArgs (v : Arena) (x : Interval) (s : Paths) (i : Nat) (value : Value) := #[some (ticketOf outside v x s i),some value,none]

def putOut (v : Arena) (x : Interval) (s : Paths) := #[none,none,some (iterator outside v x s)]

end Mutable

end ViveProofs.Libraries.BTree
