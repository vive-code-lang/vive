-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Replace.Slot
import ViveProofs.Libraries.BTree.Range.Step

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

def pathFields (v : Arena) (x : Interval) (s : Paths) :=
  [s.front.value,s.back.value,Value.word (Range.ticket v x false).toUInt64,Value.word (Range.ticket v x true).toUInt64]

def fields (tree : Value) (v : Arena) (x : Interval) (s : Paths) :=
  [tree,image v x s,Value.word x.length.toUInt64]

def iterator (v : Arena) (x : Interval) (s : Paths) := Value.record (fields v.object v x s)

def pending (v : Arena) (x : Interval) (s : Paths) (i : Nat) :=
  Value.record (fields (Replace.pending v i) v x s)

def ticketOf (v : Arena) (x : Interval) (s : Paths) (i : Nat) :=
  Value.record [pending v x s i,.word (v.slot i).toUInt64,v.key i]

def nextOut (v : Arena) (x : Interval) (s : Paths) (b : Bool) (out : Paths) :=
  if x.live then #[none,some (ticketOf v (x.next b) out (x.rank b)),some (v.value (x.rank b))]
  else #[some (iterator v x s),none,none]

def args (v : Arena) (x : Interval) (s : Paths) : Array (Option Value) := #[some (iterator v x s),none,none]

def putArgs (v : Arena) (x : Interval) (s : Paths) (i : Nat) (value : Value) := #[some (ticketOf v x s i),some value,none]

def putOut (v : Arena) (x : Interval) (s : Paths) := #[none,none,some (iterator v x s)]

end Mutable

end ViveProofs.Libraries.BTree
