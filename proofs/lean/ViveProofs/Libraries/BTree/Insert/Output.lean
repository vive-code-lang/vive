-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Code
import ViveProofs.Libraries.BTree.Insert.Model
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {P : Post} {pol : RunPolicy} {m : Memory}
  {v : Arena} {w : Indices} {x : Entry.Needle v}

theorem leaf (g : Layout p q v.projection) (h : P true (answer x root w free (.leaf a i)) m) :
    Runs p pol q m 36 (focus x root w free a i) P := by
  intro s
  refine At.write (g.body.site 36) 26 a.toUInt64 rfl ?_
  refine At.write (g.body.site 37) 27 i.toUInt64 rfl ?_
  refine Records.inject (g.body.site 38) [.word a.toUInt64,.word i.toUInt64] rfl ?_
  refine Records.pack (g.body.site 39) (fields v root w free) rfl ?_
  exact At.finish (g.body.site 40) (answer x root w free (.leaf a i)) rfl h

inductive Hit where | scan | median

def Hit.pc : Hit → Nat | .scan => 29 | .median => 54
def Hit.source : Hit → Nat | .scan => 22 | .median => 32

def landed (x : Entry.Needle v) (root : Nat) (w : Indices) (s : Supply) (i : Nat) (path : Hit) (b : Bank) :=
  (opened x root w s b).set path.source (reg i)

theorem resident (g : Layout p q v.projection) (path : Hit) (h : P true (answer x root w free (.resident i)) m) :
    Runs p pol q m path.pc (landed x root w free i path) P := by
  intro s
  cases path
  case' scan => refine At.write (g.body.site 29) 23 i.toUInt64 rfl ?_
  case' median => refine At.write (g.body.site 54) 36 i.toUInt64 rfl ?_
  all_goals
    refine Records.inject (g.body.site _) [.word i.toUInt64] rfl ?_ <;>
    refine Records.pack (g.body.site _) (fields v root w free) rfl ?_ <;>
    exact At.finish (g.body.site _) (answer x root w free (.resident i)) rfl h

end ViveProofs.Libraries.BTree.Insert
