-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Add
import Vive.Core.Reference.Library.WordMap.Scan

/-! Rehashing inserts the occupied pairs, in physical order, into a new
    backing. The partially transferred tables have disjoint keys. Their
    combined contents and count are invariant under each transfer. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t u : Table} {x : Pair}

private theorem list_cons (l : List (Option Pair)) (i : Nat)
    (hit : l[i]? = some (some x)) (before : ∀ j < i, l[j]?.join = none) :
    l.filterMap id = x :: (l.set i none).filterMap id := by
  induction l generalizing i with
  | nil => simp at hit
  | cons a l ih =>
    cases i with
    | zero =>
      have e : a = some x := Option.some.inj hit
      simp [e]
    | succ i =>
      have e : a = none := before 0 (by omega)
      have tail := ih i hit (fun j lt => before (j+1) (by omega))
      simpa [e] using tail

theorem entries_head (e : t.EmptyBefore i) (atSlot : t.at? i = some x) :
    t.entries = x :: (t.put i none).entries := by
  have hit : t.cells.toList[i]? = some (some x) := by rw [Array.getElem?_toList]; exact Option.join_eq_some.mp atSlot
  have before : ∀ j < i, t.cells.toList[j]?.join = none := by
    intro j h; rw [Array.getElem?_toList]; exact e j h
  simpa [entries,put,Array.set!_eq_setIfInBounds] using list_cons _ _ hit before

def transfer (t u : Table) := t.entries.foldl Table.add u

theorem transfer_next (e : t.EmptyBefore i) (atSlot : t.at? i = some x) (u : Table) :
    t.transfer u = (t.put i none).transfer (u.add x) := by
  rw [transfer,entries_head e atSlot,List.foldl_cons]; rfl

theorem transfer_done (empty : t.len = 0) (u : Table) : t.transfer u = u := by
  rw [transfer,show t.entries = [] from List.length_eq_zero_iff.mp empty]
  rfl

def contents (t u : Table) (k : UInt64) := t.get k <|> u.get k

structure Moving (t u : Table) : Prop where
  unique : t.Unique
  valid : u.Valid
  separate : ∀ k, t.get k ≠ none → u.get k = none
  fits : t.len+u.len ≤ u.capacity

theorem Moving.missing (h : t.Moving u) (hit : t.at? i = some x) : u.get x.key = none :=
  h.separate x.key (by rw [stored h.unique hit]; simp)

theorem Moving.space (h : t.Moving u) (hit : t.at? i = some x) : u.Accepts x := by
  have cnt := erase_len hit
  have room := h.fits
  right; omega

theorem Moving.count (h : t.Moving u) (hit : t.at? i = some x) :
    (t.put i none).len + (u.add x).len = t.len + u.len := by
  rw [h.valid.count (h.space hit).nz x,h.missing hit]
  have := erase_len hit
  simp; omega

theorem Moving.resume (h : t.Moving u) (hit : t.at? i = some x) :
    (t.put i none).Moving (u.add x) := by
  refine ⟨h.unique.erase _,h.valid.add (h.space hit),?_,?_⟩
  · intro k live
    rw [h.unique.removed hit] at live
    rw [h.valid.updated (h.space hit)]
    split at live
    · contradiction
    · rename_i ne
      rw [if_neg ne,h.separate k live]
  · rw [add_capacity,h.count hit]
    exact h.fits

theorem Moving.preserves (h : t.Moving u) (hit : t.at? i = some x) (k : UInt64) :
    (t.put i none).contents (u.add x) k = t.contents u k := by
  simp only [contents,h.unique.removed hit,h.valid.updated (h.space hit)]
  by_cases same : k = x.key
  · subst k
    rw [stored h.unique hit]
    simp
  · simp [same]

structure Combined (t u v : Table) : Prop where
  valid : v.Valid
  width : v.width = u.width
  size : v.len = t.len + u.len
  all : ∀ k, v.get k = t.contents u k

theorem Moving.correct (h : t.Moving u) : Combined t u (t.transfer u) := by
  generalize count : t.len = n
  induction n generalizing t u with
  | zero =>
    rw [transfer_done count]
    refine ⟨h.valid,rfl,by omega,?_⟩
    intro k
    have nil : t.entries = [] := List.length_eq_zero_iff.mp count
    simp [contents,get,nil]
  | succ n ih =>
    obtain ⟨x,hit,_,empty⟩ := found (t := t) (start := 0) (by simp [EmptyBefore]) (by omega)
    have := erase_len hit
    have result := ih (h.resume hit) (by omega)
    rw [transfer_next empty hit]
    exact ⟨result.valid,result.width.trans (add_width ..),result.size.trans (h.count hit),
      fun k => (result.all k).trans (h.preserves hit k)⟩

def rebuild (t : Table) (n : Nat) := t.transfer (blank n)

structure Equivalent (t u : Table) (width : Nat) : Prop where
  valid : u.Valid
  layout : u.width = width
  count : u.len = t.len
  lookup : ∀ k, u.get k = t.get k

theorem prepare (q : t.Unique) (layout : Layout n) (enough : t.len ≤ room n) : t.Moving (blank n) :=
  ⟨q,blank_valid layout,by simp,by simpa [capacity]⟩

theorem rebuilt (unique : t.Unique) (layout : Layout n) (enough : t.len ≤ room n) :
    Equivalent t (t.rebuild n) n := by
  have r := (prepare unique layout enough).correct
  exact ⟨r.valid,r.width.trans (blank_width _),by simpa [rebuild] using r.size,
    fun k => by simpa [rebuild,contents] using r.all k⟩

end Table

end Vive.Core.Reference.Library.WordMap
