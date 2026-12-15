-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Frame

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- The new pages pushed onto a pre-existing stack, in pop order.
    Setting the bottom address to zero describes the whole free list. -/
inductive Chain (w : Indices) (bottom : Nat) : List Nat → Nat → Prop where
  | nil : Chain w bottom [] bottom
  | cons (addr : Extent w a) (link : w.map a = b) (tail : Chain w bottom xs b) : Chain w bottom (a::xs) a

namespace Chain

theorem fit (x : Chain w a xs b) (start : a < UInt64.size) (width : w.size < UInt64.size) : b < UInt64.size := by
  cases x with
  | nil => exact start
  | cons addr _ _ => have := addr.size;omega

theorem moved (x : Chain w a xs b) (e : Changed w u dirty) (ok : Clear xs dirty) : Chain u a xs b := by
  induction x with
  | nil => exact .nil
  | cons addr link tail ih =>
    have keep := e.kept _ addr (ok _ List.mem_cons_self)
    exact .cons (addr.moved e.toSame) ((keep _ (by omega) (by omega)).trans link)
      (ih (fun i low => ok i (List.mem_cons_of_mem _ low)))

theorem push (x : Chain w a xs b) (y : Chain w b ys c) : Chain w a (ys++xs) c := by
  induction y with
  | nil => exact x
  | cons addr link _ ih => exact .cons addr link ih

end Chain

/-- Every old node page survives in the new subtree or on the
    free list. Pages outside the old subtree are unchanged. -/
structure Recycled (w u : Indices) (old now fresh : List Nat) (before after : Nat) : Prop where
  edit : Changed w u old
  pages : old.Perm (fresh++now)
  free_ : Chain u before fresh after

namespace Recycled

theorem refl : Recycled w w xs xs [] free free := ⟨.refl,.refl _,.nil⟩

theorem unique (r : Recycled w u xs ys add f g) (nd : xs.Nodup) : ys.Nodup :=
  (List.pairwise_append.mp (r.pages.nodup_iff.mp nd)).2.1

theorem trans (r : Recycled w u xs ys add f g) (s : Recycled u v ys zs next g h) (nd : xs.Nodup) :
    Recycled w v xs zs (next++add) f h := by
  have pair := (List.pairwise_append.mp (r.pages.nodup_iff.mp nd)).2.2
  have clear : Clear add ys := fun i a b => pair i a i b rfl
  refine ⟨r.edit.trans (s.edit.enlarge (fun i hit => r.pages.mem_iff.mpr (List.mem_append_right _ hit))),?_,
    (r.free_.moved s.edit clear).push s.free_⟩
  have order := r.pages.trans (List.Perm.append_left add s.pages)
  rw [←List.append_assoc] at order
  exact order.trans (List.Perm.append_right _ List.perm_append_comm)

end Recycled

end ViveProofs.Libraries.BTree.Pages
