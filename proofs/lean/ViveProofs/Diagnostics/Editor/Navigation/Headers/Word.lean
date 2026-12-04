-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Stream
import ViveProofs.Diagnostics.Editor.Projects.Paths

/-! Braced declaration lookup consumes exactly the shortest sequence of adjacent normalized parts spelling the declared name. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)
open Vive.Surface.Frame (symbolText)

/-- Consecutive token spellings give exactly the name. The reader
    stops at the first complete spelling, before type arguments. -/
inductive Word : List Token → String → Token × Token → Prop
  | end_ (t) : Word (t::xs) (symbolText t) (t,t)
  | more (t) (need : symbolText t ++ suffix_ ≠ symbolText t) (tail_ : Word xs suffix_ (u,v)) :
      Word (t::xs) (symbolText t ++ suffix_) (t,v)

def read : List Token → String → Option (Token × Token)
  | [],_ => none
  | t::xs,ident =>
    let part := symbolText t
    if ident == part then some (t,t)
    else if ident.startsWith part then (read xs (ident.drop part.length)).map fun range => (t,range.2)
    else none

private theorem append {s part : String} (h : s.startsWith part) : part ++ s.drop part.length = s := by
  obtain ⟨tail,equals⟩ := (Text.startsWith_iff ..).mp h
  have eq : s = part ++ String.mk tail := String.ext equals
  rw [eq,Projects.dropped]

theorem Word.read (h : Word xs n site) : read xs n = some site := by
  induction h with
  | end_ => simp [Headers.read]
  | more t need _ ih =>
    rw [Headers.read]
    simp [need,Projects.starts,Projects.dropped,ih]

theorem parsed (ts : List Token) (hit : read ts n = some site) : Word ts n site := by
  induction ts generalizing n site with
  | nil => cases hit
  | cons t ts ih =>
    rw [read] at hit
    split at hit
    · rename_i eq
      cases Option.some.inj hit;rw [eq_of_beq eq]; exact .end_ _
    rename_i ne
    split at hit
    · rename_i pref
      obtain ⟨⟨u,v⟩,next,rfl⟩ := Option.map_eq_some'.mp hit
      have eq := append pref
      have join := Word.more t (show _ ++ _ ≠ symbolText t by rw [eq]; simpa using ne) (ih next)
      rwa [eq] at join
    · cases hit

theorem flattened (d : Document) (n : String) (row index : Nat) : d.nameSpan? n row index = read (rest d row index) n := by
  rw [Document.nameSpan?]
  by_cases ok : row < d.rows.size
  · rw [if_pos ok]
    by_cases h : index < (d.row (row+1)).size
    · rw [dif_pos h,take h,read]
      dsimp only
      split
      · rfl
      split
      · rw [flattened]
      · rfl
    · rw [dif_neg h,advance (Nat.le_of_not_gt h),flattened]
  · rw [if_neg ok,empty (Nat.le_of_not_gt ok),read]
termination_by (d.rows.size-row,(d.row (row+1)).size-index)

theorem span_iff (d : Document) : d.nameSpan? n row index = some site ↔ Word (rest d row index) n site := by
  rw [flattened]
  exact ⟨parsed _,Word.read⟩

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
