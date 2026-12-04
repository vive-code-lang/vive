-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Place

/-!
# Canonical copyable results in a public vector

The declared layout supplies a word row for each alternative.
`words_iff` extracts its exact packet, including the declared
tag ordinal and zero padding, from its consecutive result lanes.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def row (at_ : Nat → Place) (i : Nat) : Lexical.Row → Clause Place
  | [] => []
  | d :: ds => ⟨at_ i,.word d⟩ :: row at_ (i+1) ds

def words (at_ : Nat → Place) (base : Nat) (shape : Lexical.Shape) : Format Place := shape.rows.map (row at_ base)

def readAt (at_ : Nat → Place) (s : Slots) (base : Nat) : Nat → List (Option Value)
  | 0 => []
  | n+1 => (at_ base).read s :: readAt at_ s (base+1) n

def wrapped (w : UInt64) := some (Value.word w)

private theorem row_iff (r : Lexical.Row) :
    (row at_ base r).holds owner (Place.read s) ↔
      ∃ ws, readAt at_ s base r.length = ws.map wrapped ∧ r.holds ws := by
  induction r generalizing base with
  | nil => simp [row,Clause.holds,readAt,Lexical.Row.holds]
  | cons d ds ih =>
    rw [row,Clause.holds,List.forall_mem_cons]
    change ((∃ w, _ = wrapped w ∧ d.contains w) ∧ Clause.holds _ _ _) ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨w,eq,x⟩,ws,es,xs⟩
      exact ⟨w :: ws,by simp [readAt,eq,es],x,xs⟩
    · rintro ⟨_ | ⟨w,ws⟩,h,holds⟩
      · contradiction
      · obtain ⟨first,rest⟩ := List.cons.inj h
        exact ⟨⟨w,first,holds.1⟩,ws,rest,holds.2⟩

theorem words_iff (shape : Lexical.Shape) :
    (words at_ base shape).holds owner (Place.read s) ↔
      ∃ ws, readAt at_ s base shape.width = ws.map wrapped ∧ shape.contains ws := by
  constructor
  · rintro ⟨_,h,ok⟩
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨ws,eq,valid⟩ := (row_iff r).mp ok
    rw [shape.sized r mem] at eq
    exact ⟨ws,eq,r,mem,valid⟩
  · rintro ⟨ws,eq,r,mem,valid⟩
    refine ⟨_,List.mem_map.mpr ⟨r,mem,rfl⟩,(row_iff r).mpr ⟨ws,?_,valid⟩⟩
    rwa [shape.sized r mem]

theorem read_slots (s : Slots) (i n : Nat) : readAt Place.slot s i n = (List.range' i n).map (s[·]!) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [List.range',readAt,Place.read,ih]

end Vive.Compiler.Correspondence.Lexical.Owned.Results
