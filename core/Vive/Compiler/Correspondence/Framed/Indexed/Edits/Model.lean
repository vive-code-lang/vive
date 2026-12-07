-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Selection
import Vive.Core.IndexedBuffer

/-! Editing one logical value by an ordinal path. Indexing an
    array and selecting a declared field both visit a member of
    a product. Buffers retain their shape. Slot updates require a resident value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits
open Core Reference

def cell? (v : Reference.Value) (i : Nat) := match v with
  | .record xs => xs[i]?
  | .buffer _ xs => xs[i]?
  | .indexed _ xs => xs[i]?.join
  | _ => none

def set (v : Reference.Value) (i : Nat) (item : Reference.Value) := match v with
  | .record xs => Reference.Value.record (xs.set i item)
  | .buffer cap xs => .buffer cap (xs.setIfInBounds i item)
  | .indexed count xs => .indexed count (xs.setIfInBounds i (some item))
  | _ => v

variable {v w item old removed : Reference.Value} {i j : Nat} {route : List Nat}

theorem set_here (valid : cell? v i = some old) : cell? (set v i item) i = some item := by
  cases v <;> try contradiction
  case record xs =>
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp valid
    simp [cell?,set,bound]
  case buffer cap xs =>
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp valid
    simp [cell?,set,bound]
  case indexed count xs =>
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp (occupiedCells.full valid)
    simp [cell?,set,bound]

theorem set_sibling (diff : j ≠ i) : cell? (set v i item) j = cell? v j := by
  cases v <;> try rfl
  all_goals simp [cell?,set,diff,Ne.symm diff]

def select (v : Reference.Value) : List Nat → Option Reference.Value
  | [] => some v
  | i::xs => (cell? v i).bind (select · xs)

def replace (v : Reference.Value) (item : Reference.Value) : List Nat → Option (Reference.Value × Reference.Value)
  | [] => some (item,v)
  | i::xs => do
    let child ← cell? v i
    let (result,old) ← replace child item xs
    return (set v i result,old)

theorem replace_cons (pick : replace v item (i::route) = some (w,old)) :
    ∃ child value, cell? v i = some child ∧ replace child item route = some (value,old) ∧ w = set v i value := by
  obtain ⟨child,found,tail_⟩ := Option.bind_eq_some.mp pick
  obtain ⟨⟨changed,removed⟩,get,reply⟩ := Option.bind_eq_some.mp tail_
  cases reply
  exact ⟨child,changed,found,get,rfl⟩

theorem replaced (updated : replace v item route = some (w,old)) :
    select v route = some old ∧ select w route = some item := by
  induction route generalizing v w with
  | nil => cases updated; exact ⟨rfl,rfl⟩
  | cons i _ ih =>
    obtain ⟨_,_,found,sub,rfl⟩ := replace_cons updated
    simpa only [select,set_here found,found,Option.bind_some] using ih sub

theorem possible : (∃ w, replace v item route = some (w,old)) ↔ select v route = some old := by
  constructor
  · rintro ⟨_,done⟩
    exact (replaced done).1
  · intro selected
    induction route generalizing v with
    | nil => cases selected; exact ⟨item,rfl⟩
    | cons i rest ih =>
      obtain ⟨child,pick,read⟩ := Option.bind_eq_some.mp selected
      obtain ⟨next,wrote⟩ := ih read
      exact ⟨set v i next,by simp [replace,pick,wrote]⟩

inductive Disjoint : List Nat → List Nat → Prop
  | part (ne : i' ≠ j') : Disjoint (i'::xs) (j'::ys)
  | child (rest : Disjoint xs ys) : Disjoint (k::xs) (k::ys)

theorem siblings (updated : replace v item route = some (w,old)) (sibling : Disjoint other route) :
    select w other = select v other := by
  induction sibling generalizing v w with
  | part diff =>
    obtain ⟨_,_,_,_,rfl⟩ := replace_cons updated
    simp only [select,set_sibling diff]
  | child _ ih =>
    obtain ⟨_,_,get,sub,rfl⟩ := replace_cons updated
    simpa only [select,set_here get,get,Option.bind_some] using ih sub

/-- Resolve the field names between each pair of subscripts
    against the instantiated declarations of the enclosing row. -/
inductive Declared (rs : List Record) (file : String) : Ty → List Residents.Selector → Ty → List Nat → Prop
  | done : Declared rs file ty [] ty []
  | step (element : Residents.element ty = some row) (member : FieldLoan.Layout rs file row fields ids child)
      (rest : Declared rs file child xs leaf tail_) :
      Declared rs file ty ((n,fields)::xs) leaf (n::ids++tail_)

end Vive.Compiler.Correspondence.Framed.Indexed.Edits
