-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Frame

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Pages
open Resident.Stable (Indices)
variable {w v u : Indices}

def copy (w v : Indices) (a i : Nat) := WordCopy.Copied w v (a+1+i) (a+1+i+1) 0 (w.map a-i)
def filled (w v : Indices) (a i slot : Nat) := (v.write (a+1+i) slot).write a (w.map a+1)

structure Filled (w u : Indices) (a i slot : Nat) : Prop where
  edit : Changed w u [a]
  count : u.map a=w.map a+1
  marker : u.map (a+10)=w.map (a+10)
  here : u.map (a+1+i)=slot
  left : ∀ j, j<i → u.map (a+1+j)=w.map (a+1+j)
  right : ∀ j, i≤j → j<w.map a → u.map (a+1+j+1)=w.map (a+1+j)

theorem changed (area : Extent w a) (low : i≤w.map a) (small : w.map a<9)
    (fit : slot<UInt64.size) (move : copy w v a i) : Filled w (filled w v a i slot) a i slot := by
  let t := v.write (a+1+i) slot
  let u := filled w v a i slot
  have length := area.size
  unfold copy at move
  have size : t.size=w.size := Indices.size_write.trans move.size
  have := move.size
  have width : 9<UInt64.size := by decide
  have same : w.Same u := ⟨move.id_,Indices.size_write.trans size⟩
  have other (j : Nat) (off : j≠a) (away : j≠a+1+i) : u.map j=v.map j :=
    (t.kept off.symm).trans (v.kept away.symm)
  have kept (j : Nat) (far : j<a ∨ a+w.map a+2≤j) : u.map j=w.map j := by
    rw [other _ (by omega) (by omega),move.outside _ (by unfold WordCopy.region;omega)]
  have edit : Changed w u [a] := .page same area (by simp) fun i off => kept i (by omega)
  refine ⟨edit,t.at_write (by omega) (by omega),kept _ (by omega),?_,?_,?_⟩
  · exact (t.kept (by omega)).trans (v.at_write (by omega) fit)
  · intro j live
    exact (other _ (by omega) (by omega)).trans (move.outside _ (by unfold WordCopy.region;omega))
  intro j before end_
  have next := move.entry (j-i) (by omega) (by omega)
  rw [show a+1+i+1+(j-i)=a+1+j+1 by omega,show a+1+i+(j-i)=a+1+j by omega] at next
  exact (other _ (by omega) (by omega)).trans next

end ViveProofs.Libraries.BTree.Insert.Leaf
