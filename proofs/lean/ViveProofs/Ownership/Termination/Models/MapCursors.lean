-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.MapQueries

/-!
# Maps consumed through an iterator or a drain

A valid table starts a cursor at position zero. Advancing
requires a well-formed layout, a bounded cursor, and a
vacant prefix. An exhausted drain returns an empty valid
map, which can be reused by ordinary map operations.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.WordMap.Iteration
open ViveProofs.Libraries.Authored.Catalog (scalar)

namespace Mapping.Iteration

def cell (k : Kind) := Cell.collection (if k = .into then tableIterModel else tableDrainModel)
  Cursor.Ready (·.value k) (by cases k <;> exact fun _ => Iff.rfl)

def take (k : Kind) : Entry :=
  let l := ViveProofs.Libraries.Authored.Catalog.packed [some 0,none] 1
  fromCatalog ⟨[.table,.vacant],fun ok => if ok then [.vacant,cell k] else [.table]⟩ (spec := l.spec (Inspect.spec (.public_ (.enter k))))
    (ViveProofs.Libraries.Authored.Catalog.Map.enter k).read? (by
      rintro ⟨v,_,_⟩ p m
      have ready : (Cursor.fromMap v.val).Ready := Cursor.Ready.fresh v.property.layout
      exact ⟨⟨_,ready,p,m⟩,rfl,rfl,rfl,((),⟨_,ready⟩,()),rfl⟩)

def next (k : Kind) : Entry :=
  fromCatalog ⟨[cell k,.vacant,.vacant],fun _ => [cell k]⟩ (spec := Inspect.spec (.next k))
    (ViveProofs.Libraries.Authored.Catalog.Map.next k).read? (by
      rintro ⟨v,_,_,_⟩ p m
      exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,(⟨_,v.property.next⟩,()),rfl⟩)

def exit : Kind → Interface
  | .into => ⟨[.tableIter],fun ok => if ok then [] else [.tableIter]⟩
  | .drain => ⟨[.tableDrain,.vacant],fun ok => if ok then [.vacant,.table] else [.tableDrain]⟩

private theorem finished (r : Inspect.Request) (k : Kind) :
    ∃ data, Library.Prefix (encoded ((exit k).post (Inspect.spec (.finish k) r).ok) data)
      (Inspect.spec (.finish k) r).out := by
  cases k <;> simp only [exit,Inspect.spec,Task.ok,Task.output] <;> cases h : r.cur.head
  · exact ⟨(),by simp [encoded,emit,Library.Prefix]⟩
  · have some_ : r.cur.len ≠ 0 := fun empty => by rw [r.cur.empty.mpr empty] at h; cases h
    rw [if_neg some_]
    exact ⟨(⟨_,r.ready⟩,()),rfl⟩
  · have z := r.cur.empty.mp h
    rw [if_pos z]
    exact ⟨((),⟨_,r.ready.recover z⟩,()),rfl⟩
  · have some_ : r.cur.len ≠ 0 := fun empty => by rw [r.cur.empty.mpr empty] at h; cases h
    rw [if_neg some_]
    exact ⟨(⟨_,r.ready⟩,()),rfl⟩

def finish (k : Kind) : Entry :=
  fromCatalog (exit k) (spec := Inspect.spec (.finish k))
    (ViveProofs.Libraries.Authored.Catalog.Map.finish k).read? (by
      cases k <;> rintro ⟨v,rest⟩ p m <;>
        exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,finished _ _⟩)

def release (k : Kind) : Entry :=
  fromCatalog ⟨[cell k],fun _ => []⟩ (spec := (scalar 1).spec (Inspect.spec (.public_ (.release k))))
    (ViveProofs.Libraries.Authored.Catalog.Map.drop k).read? (by
      rintro ⟨v,_⟩ p m
      exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,(),rfl⟩)

def count (k : Kind) : Entry :=
  let c := if k = .into then cell k else (cell k).borrow (fun _ => rfl)
  fromCatalog ⟨[c,.vacant],fun _ => [c,.word]⟩ (spec := (scalar 1 true).spec (Inspect.spec (.public_ (.count k))))
    (ViveProofs.Libraries.Authored.Catalog.Map.count k).read? (by
      cases k <;> rintro ⟨v,_,_⟩ p m <;>
        exact ⟨⟨v.val,v.property,p,m⟩,rfl,rfl,rfl,(v,v.val.len.toUInt64,()),rfl⟩)

def entries := [Kind.into,.drain].flatMap fun k => [take k,next k,count k,finish k,release k]

end Mapping.Iteration

end ViveProofs.Ownership.Termination.Models
