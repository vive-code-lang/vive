-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Plan
import ViveProofs.Libraries.BTree.Insert.Map.Replace
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree.Insert.Map

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {x : Entry.Needle v}

inductive Mode where | strict | absent | put deriving DecidableEq
inductive Status where | denied | duplicate | added deriving DecidableEq

def Status.ok : Status → Mode → Bool
  | .denied,_ | .duplicate,.strict => false
  | _,_ => true

def fields (op : Mode) (v : Arena) (key val bit : Option Value) : Slots :=
  if op=.absent then #[some v.object,key,val,bit] else #[some v.object,key,val]

def input (op : Mode) (v : Arena) (key val : Value) := fields op v (some key) (some val) none
def output (op : Mode) (s : Status) (v : Arena) (key val : Value) :=
  if s.ok op then fields op v none none (word (if s=.added then 1 else 0)) else input op v key val

/-- On a duplicate, try-insert returns both inputs, insert-if-absent
    releases both, and put keeps the resident key and the new value. -/
inductive Outcome (x : Entry.Needle v) (val : Value) (pol : RunPolicy) (m : Memory) :
    Mode → Status → Arena → Memory → Prop where
  | denied (no : Selection x pol m out none after) : Outcome x val pol m op .denied out after
  | added (site : Selection x pol m u (some (.leaf a i)) after)
      (add : Leaf.Inserted u out a i x.needle val x.place) : Outcome x val pol m op .added out after
  | keep (yes : Selection x pol m out (some (.resident slot)) m) : Outcome x val pol m .strict .duplicate out m
  | discard (yes : Selection x pol m out (some (.resident slot)) m) :
      Outcome x val pol m .absent .duplicate out (release x.needle (release val m))
  | replace {u : Arena} (yes : Selection x pol m u (some (.resident (u.slot i))) m) (hit : x.rank=some i) (live : i<u.n) :
      Outcome x val pol m .put .duplicate (Entry.Replace.tree u i live val) (release x.needle (release (u.value i) m))

theorem Outcome.ready (r : Outcome x val pol m op status out after) (init : Available v) : Available out := by
  cases r with
  | denied no => exact (no.ready init).2
  | added _ add => exact add.ready
  | keep yes | discard yes => exact (yes.ready init).2
  | replace yes _ live => exact (yes.ready init).2.replace live _ _

def post (op : Mode) (x : Entry.Needle v) (val : Value) (pol : RunPolicy) (m : Memory) : Post :=
  fun b ys after => ∃ out status, b=status.ok op ∧ ys=output op status out x.needle val ∧
    Outcome x val pol m op status out after

end ViveProofs.Libraries.BTree.Insert.Map
