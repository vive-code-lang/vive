-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Positions
import ViveProofs.Codes.Lookup.Producer.Span
import ViveProofs.Codes.Lookup.Producer.Permutation

/-! Offsets record the exact byte end of each key. Rounding
    that end up to a word index gives the total number of
    words contributed by the preceding entries. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Packing (byteEnd)

def ceiling (n : Nat) := (n+7)/8

def initial := start Entry.words

def stop (es : List Entry) (i : Nat) := (es.take i).foldl byteEnd 0

private theorem advance (h : WellSized e) (n : Nat) : ceiling (byteEnd n e) = ceiling n + e.words.length := by
  unfold WellSized at h
  unfold byteEnd ceiling
  omega

private theorem walk (ok : Shaped es) (n : Nat) :
    ceiling (es.foldl byteEnd n) = ceiling n + (es.flatMap Entry.words).length := by
  induction es generalizing n with
  | nil => simp
  | cons e es ih =>
    obtain ⟨shape,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.foldl_cons,ih rest,advance shape]
    simp [Nat.add_assoc]

theorem rounded (ok : Shaped es) (i : Nat) : ceiling (stop es i) = initial es i := by
  have pre : Shaped (es.take i) := fun _ m => ok _ (List.mem_of_mem_take m)
  simpa [initial,start,stop,ceiling] using walk pre 0

theorem end_at (ok : Shaped es) (found : es[i]? = some e) : stop es (i+1) = 8*initial es i + e.size := by
  unfold stop
  rw [first found,List.foldl_append]
  change 8*ceiling (stop es i) + e.size = _
  rw [rounded ok]

theorem end_le (ok : Shaped es) (i : Nat) : stop es i ≤ 8*(es.flatMap Entry.words).length := by
  have r := rounded ok i
  unfold initial ceiling at r
  have bound := start_le Entry.words es i
  omega

def base := start (id : List Entry → List Entry)

private theorem total_ (groups : List (List Entry)) (n : Nat) :
    groups.foldl (fun v xs => v+xs.length) n = n + groups.flatten.length := by
  induction groups generalizing n with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem boundary_at (bs : List (List Entry)) (fit : i ≤ bs.length) :
    (Packing.collect bs).boundaries[i]? = some (base bs i) := by
  unfold Packing.collect
  dsimp only
  rw [position_at _ _ fit,total_]
  simp [base,start,List.flatMap]

end ViveProofs.Codes.Lookup.Producer
