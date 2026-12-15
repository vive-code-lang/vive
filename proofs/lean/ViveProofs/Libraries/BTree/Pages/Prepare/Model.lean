-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Find
import ViveProofs.Libraries.BTree.Pages.Chain

namespace ViveProofs.Libraries.BTree.Pages.Prepare

open Vive.Core Reference IndexedSort
open Resident.Stable (Indices)

/-- Every original rank in the selected child remains in the
    chosen child, even when borrowing or merging moved a separator. -/
structure Descent (w u : Indices) (parent h : Nat) (old next : Row) (i j free head : Nat)
    (pages : List Nat) : Prop where
  block : Block u parent (h+1) next
  link : j ≤ next.count
  ready : 5 ≤ u.map (next.child j).addr
  count : next.count ≤ old.count ∧ old.count ≤ next.count+1
  order : next.slots=old.slots
  lower : next.start j ≤ old.start i
  upper : old.stop i ≤ next.stop j
  custody : Recycled w u (old.part parent).pages (next.part parent).pages pages free head

def args (w : Indices) (a i free : Nat) : Slots := #[w.slot,reg a,reg i,reg free,none]
def fields (w : Indices) (a i free child : Nat) := #[w.slot,reg a,reg i,reg free,reg child]

def post (w : Indices) (a h : Nat) (old : Row) (i free : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ (u : Indices) (t : Row) (j head : Nat) (pages : List Nat), b=true ∧
    ys=fields u a i head (t.child j).addr ∧ after=m ∧ Descent w u a h old t i j free head pages

namespace Descent

theorem unchanged (old : Block w a (h+1) r) (live : i ≤ r.count) (size : 5 ≤ w.map (r.child i).addr) :
    Descent w w a h r r i i free free [] :=
  ⟨old,live,size,by omega,rfl,by omega,by omega,.refl⟩

theorem first (x : Descent w u a h r s 0 j f g xs) : j=0 := by
  have low := x.lower
  rw [Row.first] at low
  by_cases eq : j=0
  · exact eq
  have here := s.ordered (i:=0) (j:=j) (by omega) x.link
  omega

theorem last (x : Descent w u a h r s r.count j f g xs) : j=s.count := by
  have high := x.upper
  rw [Row.last,←x.order] at high
  have := x.link
  by_cases eq : j=s.count
  · exact eq
  have here := s.ordered (i:=j) (j:=s.count) (by omega) (by omega)
  have full := s.last
  unfold Row.stop at *
  omega

end Descent

end ViveProofs.Libraries.BTree.Pages.Prepare
