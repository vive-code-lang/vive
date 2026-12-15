-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Model

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- Exactly one sparse handle leaves the in-order sequence. -/
def Removed (xs ys : List Nat) (i slot : Nat) :=
  ∃ l r, xs=l++slot::r ∧ ys=l++r ∧ i=l.length

namespace Removed

theorem size (e : Removed xs ys i s) : i < xs.length ∧ ys.length+1=xs.length := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := e
  simp only [List.length_append,List.length_cons];omega

theorem surround (e : Removed xs ys i s) (lo hi : List Nat) :
    Removed (lo++xs++hi) (lo++ys++hi) (lo.length+i) s := by
  obtain ⟨l,r,rfl,rfl,rfl⟩ := e
  exact ⟨lo++l,r++hi,by simp [List.append_assoc],by simp [List.append_assoc],by simp⟩

theorem first (e : Removed xs ys 0 s) : xs=s::ys := by
  obtain ⟨l,r,rfl,rfl,eq⟩ := e
  have : l=[] := List.length_eq_zero_iff.mp eq.symm
  simp [this]

theorem last (e : Removed xs ys (xs.length-1) s) : xs=ys++[s] := by
  obtain ⟨l,r,rfl,rfl,eq⟩ := e
  have : r=[] := List.length_eq_zero_iff.mp (by simp only [List.length_append,List.length_cons] at eq;omega)
  simp [this]

end Removed

/-- A top-down erasure never removes more than one separator
    at a level or changes its root address during descent. -/
structure Reduced (w u : Indices) (depth : Nat) (old next : Part) (free head : Nat) (pages : List Nat) : Prop where
  live : Live u depth next
  addr : next.addr=old.addr
  bound : w.map old.addr ≤ u.map next.addr+1
  custody : Recycled w u old.pages next.pages pages free head

theorem Reduced.ready (x : Reduced w u h a b f g pages) (five : 5 ≤ w.map a.addr) : Ready u h b :=
  ⟨x.live,fun _ => by have := x.bound;omega⟩

theorem Recycled.surround (e : Recycled w u xs ys fresh free head) (a b : List Nat) :
    Recycled w u (a++xs++b) (a++ys++b) fresh free head := by
  refine ⟨e.edit.enlarge (fun _ hit => List.mem_append_left _ (List.mem_append_right _ hit)),?_,e.free_⟩
  have one := List.Perm.append_right b (List.Perm.append_left a e.pages)
  have two := List.Perm.append_right (ys++b) (List.perm_append_comm (l₁:=a) (l₂:=fresh))
  simp only [List.append_assoc] at one two ⊢
  exact one.trans two

end ViveProofs.Libraries.BTree.Pages
