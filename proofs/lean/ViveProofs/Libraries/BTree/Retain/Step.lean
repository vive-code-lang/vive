-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Header
import ViveProofs.Libraries.BTree.Retain.Choice

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open Traversal

def box (set : Bool) (item : Value) := if set then Owned.wrap item else item
def removed (set : Bool) (v : Arena) (i : Nat) := if set then v.key i else v.pair i

def begin_ (set : Bool) (v : Arena) (t : Option Tape) :=
  Owned.args (box set v.object) (t.map fun s => box set ((State.init v).image v s))

def atRank (set : Bool) (u : State) (v : Arena) (s : Tape) (k : Option Nat) :=
  Owned.args (box set (u.image v s)) (k.map fun i => box set (u.read v s i))

def stepPost (set : Bool) (u : State) (v : Arena) (s : Tape) (k : Nat) (m : Memory) :=
  Mutable.Cursor.stepPost (fun a _ => atRank set u a) v 0 s k m

variable {set : Bool} {v : Arena} {u : State}

theorem opening (g : Method.Impl p q set .start) (tree : Shape v z) :
    Produces p pol (Machine.frame q (begin_ set v none)) m (Mutable.Cursor.openPost (begin_ set v) v 0 0 pol z m) := by
  cases set
  · exact Open.worker g tree
  · exact Open.Set.worker g tree

theorem step (g : Method.Impl p q set .next) (u : State) (ready : Current v 0 s k) :
    Produces p pol (Machine.frame q (atRank set u v s none)) m (stepPost set u v s k m) := by
  cases set
  · exact Read.worker g u ready
  · exact Read.Set.worker g u ready

theorem key (g : Method.Impl p q set .key) (s : Tape) (live : i < v.n) (hit : u.holds v i) :
    ∃ n, Returns p pol n (Machine.frame q #[ref (box set (u.read v s i)),none]) m true
      #[ref (box set (u.read v s i)),ref (v.key i)] m := by
  cases set
  · exact Key.worker g s live hit
  · exact Key.Set.worker g s live hit

theorem keep (g : Method.Impl p q set .keep) (s : Tape) (live : i < v.n) (room : v.slot i < u.links.size) :
    ∃ n, Returns p pol n (Machine.frame q #[some (box set (u.read v s i)),none]) m true
      #[none,some (box set ((u.keep v i).image v s))] m := by
  cases set
  · exact Keep.worker g s live room
  · exact Keep.Set.worker g s live room

theorem remove (g : Method.Impl p q set .remove) (s : Tape) (live : i < v.n)
    (room : v.slot i < u.links.size) (hit : u.holds v i) :
    ∃ n, Returns p pol n (Machine.frame q #[some (box set (u.read v s i)),none,none]) m true
      #[none,some (removed set v i),some (box set ((u.take v i).image v s))] m := by
  cases set
  · exact Take.worker g s live room hit
  · exact Take.Set.worker g s live room hit

end Retain

end ViveProofs.Libraries.BTree
