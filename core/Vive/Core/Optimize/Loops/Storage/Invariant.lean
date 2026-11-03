-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Loops.Storage.Directory

/-- The heads are always active. Cell successors are active exactly when the
cell is occupied. A vacant cell's physical free-list word is unobservable in
this projection. The list ends at the capacity guaranteed by the geometry. -/
structure Table where
  heads : Nat
  edges : List (Option Nat)

def Table.present (s : Table) (i : Nat) := s.edges[s.heads + i]?.join.isSome

def Valid (s : Table) := ∀ k, 0 < k →
  s.edges.count (some k) = if s.present (k-1) then 1 else 0

def empty (heads cap : Nat) : Table :=
  ⟨heads,List.replicate heads (some 0) ++ List.replicate cap none⟩

/-- A doubled directory size minus one cannot collide with the empty-table
mask, including in the wrapping word semantics used by the constructor. -/
theorem doubled_mask_ne_zero (cap : UInt64) : cap + cap - 1 ≠ 0 := by
  intro zero
  have word := congrArg UInt64.toNat zero
  rw [UInt64.toNat_sub,UInt64.toNat_add] at word
  simp [UInt64.size] at word
  omega

theorem empty_valid (heads cap : Nat) : Valid (empty heads cap) := by
  intro k hk
  have z : 0 ≠ k := by omega
  have hlen : (List.replicate heads (some 0)).length ≤ heads + (k-1) := by simp
  simp only [empty,Table.present,List.count_append,List.count_replicate,
    List.getElem?_append_right hlen,List.length_replicate,List.getElem?_replicate]
  by_cases inside : heads + (k-1) - heads < cap <;> simp [inside, z, beq_iff_eq]

private theorem count_replace {xs : List (Option Nat)} {old : Option Nat}
    (h : xs[i]? = some old) (new : Option Nat) (k : Nat) :
    (xs.set i new).count (some k) + (if old == some k then 1 else 0) =
      xs.count (some k) + (if new == some k then 1 else 0) := by
  obtain ⟨fit,atIndex⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.count_set fit,atIndex]
  by_cases equal : old = some k
  · have mem := List.getElem_mem fit
    rw [atIndex,equal] at mem
    have pos : 0 < xs.count (some k) := List.count_pos_iff.mpr mem
    rw [equal]
    simp only [beq_self_eq_true,ite_true]
    omega
  · simp [equal]

private theorem same_presence {xs : List (Option Nat)} (old : xs[i]? = some (some before))
    (after : Nat) (j : Nat) :
    ((xs.set i (some after))[j]?).join.isSome = xs[j]?.join.isSome := by
  by_cases equal : i = j
  · subst j
    have ⟨fit,_⟩ := List.getElem?_eq_some_iff.mp old
    simp [List.getElem?_set,fit,old]
  · simp [List.getElem?_set,equal]

def insert (s : Table) (parent i oldTarget : Nat) : Table :=
  {s with edges := (s.edges.set parent (some (i+1))).set (s.heads+i) (some oldTarget)}

theorem insert_valid (v : Valid s) (old : s.edges[parent]? = some (some t))
    (vacant : s.edges[s.heads+i]? = some none) : Valid (insert s parent i t) := by
  intro k hk
  have different : parent ≠ s.heads+i := by
    intro e
    rw [e,vacant] at old
    cases old
  let changed := s.edges.set parent (some (i+1))
  have emptyCell : changed[s.heads+i]? = some none := by simp [changed,List.getElem?_set,different,vacant]
  have a := count_replace old (some (i+1)) k
  have b := count_replace emptyCell (some t) k
  have c := v k hk
  have other (j : Nat) := same_presence old (i+1) j
  have fit := (List.getElem?_eq_some_iff.mp emptyCell).choose
  have cancel : (insert s parent i t).edges.count (some k) =
      s.edges.count (some k) + (if i+1 == k then 1 else 0) := by
    change (changed.set (s.heads+i) (some t)).count (some k) = _
    simp only [beq_iff_eq,Option.some.injEq,reduceCtorEq,ite_false,Nat.add_zero] at a b
    simp only [beq_iff_eq]
    change changed.count (some k) + _ = _ at a
    omega
  have before : s.present i = false := by simp [Table.present,vacant]
  have after : (insert s parent i t).present i = true := by
    change ((changed.set (s.heads+i) (some t))[s.heads+i]?).join.isSome = true
    simp [List.getElem?_set,fit]
  rw [cancel,c]
  by_cases hit : i+1 = k
  · subst k
    simp [before,after]
  · have diff : s.heads+i ≠ s.heads+(k-1) := by omega
    have unchanged : (insert s parent i t).present (k-1) = s.present (k-1) := by
      change ((changed.set (s.heads+i) (some t))[s.heads+(k-1)]?).join.isSome = _
      rw [List.getElem?_set,if_neg diff]
      exact other _
    simp [unchanged,hit]

def remove (s : Table) (parent i successor : Nat) : Table :=
  {s with edges := (s.edges.set parent (some successor)).set (s.heads+i) none}

theorem remove_valid (v : Valid s) (old : s.edges[parent]? = some (some (i+1)))
    (next : s.edges[s.heads+i]? = some (some t)) : Valid (remove s parent i t) := by
  intro k hk
  let changed := s.edges.set parent (some t)
  have liveCell : changed[s.heads+i]? = some (some t) := by
    by_cases equal : parent = s.heads+i
    · have ⟨fit,_⟩ := List.getElem?_eq_some_iff.mp old
      subst parent
      simp [changed,List.getElem?_set,fit]
    · simp [changed,List.getElem?_set,equal,next]
  have a := count_replace old (some t) k
  have b := count_replace liveCell none k
  have c := v k hk
  have other (j : Nat) := same_presence old t j
  have fit := (List.getElem?_eq_some_iff.mp liveCell).choose
  have cancel : (remove s parent i t).edges.count (some k) + (if i+1 == k then 1 else 0) =
      s.edges.count (some k) := by
    change (changed.set (s.heads+i) none).count (some k) + _ = _
    simp only [beq_iff_eq,Option.some.injEq,reduceCtorEq,ite_false,Nat.add_zero] at a b
    simp only [beq_iff_eq]
    change changed.count (some k) + _ = _ at a
    omega
  have before : s.present i = true := by simp [Table.present,next]
  have after : (remove s parent i t).present i = false := by
    change ((changed.set (s.heads+i) none)[s.heads+i]?).join.isSome = false
    simp [List.getElem?_set,fit]
  by_cases hit : i+1 = k
  · subst k
    simp [before] at c
    simp only [beq_self_eq_true,ite_true] at cancel
    simp [after]
    omega
  · have diff : s.heads+i ≠ s.heads+(k-1) := by omega
    have unchanged : (remove s parent i t).present (k-1) = s.present (k-1) := by
      change ((changed.set (s.heads+i) none)[s.heads+(k-1)]?).join.isSome = _
      rw [List.getElem?_set,if_neg diff]
      exact other _
    simp [hit] at cancel
    rw [cancel,c,unchanged]

theorem target_present {s : Table} {p k : Nat} (v : Valid s) (read : s.edges[p]? = some (some k)) (nonzero : 0 < k) :
    s.present (k-1) = true := by
  obtain ⟨h,atIndex⟩ := List.getElem?_eq_some_iff.mp read
  have pos : 0 < s.edges.count (some k) := List.count_pos_iff.mpr (atIndex ▸ List.getElem_mem h)
  rw [v k nonzero] at pos
  cases flag : s.present (k-1) <;> simp [flag] at *

/-- Committed updates compose across loop backedges. A refused operation
can preserve the original table. Rehash starts a new history at an empty
directory and installs that table when all insertions have succeeded. -/
inductive Transfers (start : Table) : Table → Prop where
  | unchanged : Transfers start start
  | inserted (prior : Transfers start s) (previous : s.edges[p]? = some (some t))
      (vacant : s.edges[s.heads+i]? = some none) : Transfers start (insert s p i t)
  | removed (prior : Transfers start s) (linked : s.edges[p]? = some (some (i+1)))
      (successor : s.edges[s.heads+i]? = some (some t)) : Transfers start (remove s p i t)

theorem Transfers.valid (steps : Transfers start finish) (initial : Valid start) : Valid finish := by
  induction steps with
  | unchanged => exact initial
  | inserted _ previous vacant ih => exact insert_valid ih previous vacant
  | removed _ linked successor ih => exact remove_valid ih linked successor

theorem rehash_valid (steps : Transfers (empty heads cap) installed) : Valid installed :=
  steps.valid (empty_valid heads cap)

end Vive.Core.Loops.Storage.Directory
