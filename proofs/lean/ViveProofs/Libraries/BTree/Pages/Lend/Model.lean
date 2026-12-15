-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Code

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Vive.Core Reference IndexedSort
open Resident.Stable (Indices)

def targetKey (x : Site) (back : Bool) := if back then x.right+1 else x.left+5
def targetEdge (x : Site) (back : Bool) := if back then x.right+10 else x.left+15
def up (x : Site) (back : Bool) (w : Indices) :=
  if back then w.map (x.left+w.map x.left) else w.map (x.right+1)
def edge (x : Site) (back : Bool) (w : Indices) :=
  if back then w.map (x.left+10+w.map x.left) else x.first w

def put (x : Site) (back : Bool) (w v : Indices) := v.write (targetKey x back) (x.slot w)
def lift (x : Site) (back : Bool) (w v : Indices) := (put x back w v).write (x.point+1) (up x back w)
def fill (x : Site) (back : Bool) (w v : Indices) :=
  if x.first w=0 then lift x back w v else (lift x back w v).write (targetEdge x back) (edge x back w)

def finish (x : Site) (back : Bool) (w v : Indices) :=
  (v.write (sibling x back) (count x back w-1)).write (child x back) 5

/-- Both directions shift a slice in the right page. A left
    loan opens space before writing. A right loan saves its
    key and first edge before closing the gap. -/
def adjust (x : Site) (back : Bool) (w t : Indices) :=
  if back then ∃ v, Sliced w v x.right (x.right+1) 4 (x.first w) ∧ t=fill x true w v
  else Sliced (fill x false w w) t (x.right+1) x.right (w.map x.right-1) (x.first w)

def result (x : Site) (back : Bool) (w u : Indices) :=
  ∃ t, adjust x back w t ∧ u=finish x back w t

def post (x : Site) (back : Bool) (w : Indices) (m : Memory) : Post := fun b ys after =>
  ∃ u, b=true ∧ ys=args x back u ∧ after=m ∧ result x back w u

def ready (x : Site) (back : Bool) (w t : Indices) (s : Bank) :=
  (bank x back t s).set 5 (reg (count x back w))

variable {x : Site} {w v t : Indices} {back : Bool}

theorem fillSame : v.Same (fill x back w v) := by
  unfold fill
  split <;> exact ⟨rfl,by simp [lift,put]⟩

theorem adjustSame (a : adjust x back w t) : w.Same t := by
  cases back with
  | false => exact fillSame.trans (Moved.same a)
  | true => obtain ⟨v,h,rfl⟩ := a;exact h.same.trans fillSame

theorem finishSame : v.Same (finish x back w v) := ⟨rfl,by simp [finish]⟩

end ViveProofs.Libraries.BTree.Pages.Lend
