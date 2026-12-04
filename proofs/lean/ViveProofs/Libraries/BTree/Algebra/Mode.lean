-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Selection.Boundary
import ViveProofs.Libraries.BTree.Algebra.Side.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

open Selection (trimmed)

inductive Mode where
  | merge (kind : Kind)
  | probe (hit : Bool)
  | right
  | done
  | edge (last : Bool)
  | drain
  | skip (last : Bool)
  deriving DecidableEq

def Mode.word : Mode → UInt64
  | .merge k => k.number
  | .probe true => 4
  | .right => 5
  | .probe false => 6
  | .done => 7
  | .edge false => 8
  | .edge true => 9
  | .drain => 10
  | .skip false => 11
  | .skip true => 12

def Mode.leftOn : Mode → Bool
  | .right | .done | .edge _ => false
  | _ => true
def Mode.rightOn : Mode → Bool
  | .right | .merge _ => true
  | _ => false

def Mode.contents (m : Mode) (t : Trees) (i j : Nat) : Report := match m with
  | .merge k => pending t k i j
  | .probe want => search t want i
  | .right => search t.flip true j
  | .done => settled
  | .edge b => ⟨tie t.a.order (t.a.key (if b then t.a.n-1 else 0)),1,1⟩
  | .drain => ⟨suffix t.a i,count_ t.a i,count_ t.a i⟩
  | .skip b => ⟨if b then trimmed t.a i else suffix t.a (i+1),count_ t.a (i+1),count_ t.a (i+1)⟩

inductive Plan (t : Trees) : Kind → Mode → Prop where
  | together : Plan t k (.merge k)
  | leftFound (small : t.a.n ≤ t.b.n/16) : Plan t .intersection (.probe true)
  | leftMissing (small : t.a.n ≤ t.b.n/16) : Plan t .difference (.probe false)
  | rightFound (small : t.b.n ≤ t.a.n/16) : Plan t .intersection .right
  | done (h : combines t k 0 0 = nil) : Plan t k .done
  | edge (last : Bool) (hit : Selection.sole t (if last then t.a.n-1 else 0)) : Plan t .intersection (.edge last)
  | drain (h : t.holds false 0 0) : Plan t .difference .drain
  | skip (last : Bool) (hit : Selection.sole t (if last then t.a.n-1 else 0)) : Plan t .difference (.skip last)

abbrev Mode.atStart (m : Mode) (t : Trees) :=
  m.contents t (Side.Open.at_ t.a m.leftOn) (Side.Open.at_ t.b m.rightOn)

theorem Plan.denotes (h : Plan t k c) : (c.atStart t).members = combines t k 0 0 := by
  cases h with
  | together => rfl
  | leftFound _ | leftMissing _ | rightFound _ =>
    funext x; apply propext
    simp [Mode.atStart,Mode.contents,Side.Open.at_,Mode.leftOn,Mode.rightOn,search,seeking,filter,combines,Kind.select,Kind.test,Trees.flip,and_comm]
  | done eq => exact eq.symm
  | edge b hit => exact (Selection.common hit).symm
  | drain h => exact (Selection.allDifference h).symm
  | skip b hit =>
    cases b
    · exact (Selection.dropFirst hit).symm
    · exact (Selection.dropLast hit).symm

inductive Filtering where | common | absent deriving DecidableEq
def Filtering.kind : Filtering → Kind | .common => .intersection | .absent => .difference

def Filtering.ordered (f : Filtering) (t : Trees) :=
  if t.a.n ≤ t.b.n/16 then Mode.probe (f == .common)
  else if f = .common ∧ t.b.n ≤ t.a.n/16 then Mode.right
  else Mode.merge f.kind

def Filtering.apart (f : Filtering) := if f=.common then Mode.done else .drain
def Filtering.touch (f : Filtering) (b : Bool) := if f=.common then Mode.edge b else .skip b

theorem Filtering.order (f : Filtering) (t : Trees) : Plan t f.kind (f.ordered t) := by
  unfold ordered
  split
  · cases f <;> constructor <;> assumption
  split
  · rename_i h
    obtain ⟨rfl,sm⟩ := h
    exact .rightFound sm
  · exact .together

theorem Filtering.separated (f : Filtering) (h : t.holds false 0 0) : Plan t f.kind f.apart := by
  cases f
  · exact .done (Selection.emptyCommon h)
  · exact .drain h

theorem Filtering.sole (f : Filtering) (b : Bool) (h : Selection.sole t (if b then t.a.n-1 else 0)) :
    Plan t f.kind (f.touch b) := by
  cases f
  · exact .edge b h
  · exact .skip b h

theorem Filtering.empty (f : Filtering) (h : t.a.n=0) : Plan t f.kind .done := by
  cases f
  · exact .done (endLeft (k:=.intersection) rfl (by omega))
  · exact .done (endLeft (k:=.difference) rfl (by omega))

end Algebra

end ViveProofs.Libraries.BTree
