-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Alignment
import Vive.Core.Reference.Operations

/-! Transfer the demanded bits through ordered call arguments, suspended locals, and restoration of shared window parents. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow
variable {s t : Slots} {entry d : Need} {args : List Nat}

private theorem slot (cells : Slots) (i : Nat) : cells[i]! = cells[i]?.join := by
  rw [getElem!_def]; cases cells[i]? <;> rfl

theorem Aligned.get (h : Aligned d s t) (i : Nat) : CellBits (d i) s[i]! t[i]! := by
  simpa only [slot] using h.cell i

theorem indexed {xs : List α} {a : α} {j : Nat} : (a,j) ∈ xs.zipIdx ↔ xs[j]? = some a := by
  rw [List.mem_iff_getElem?]
  simp [List.getElem?_zipIdx,Option.map_eq_some]
  constructor
  · rintro ⟨_,_,eq,rfl,rfl⟩; exact eq
  · exact fun h => ⟨j,a,h,rfl,rfl⟩

private theorem passed (xs : List (Nat × Nat))
    (h : Aligned (xs.foldl (fun r (i,j) => update r i (entry j)) d) s t) :
    Aligned d s t ∧ ∀ i j, (i,j) ∈ xs → CellBits (entry j) s[i]! t[i]! := by
  induction xs generalizing d with
  | nil => exact ⟨h,by simp⟩
  | cons p rest ih =>
    obtain ⟨cur,tail⟩ := ih h
    refine ⟨cur.retains,fun i j mem => ?_⟩
    rcases List.mem_cons.mp mem with same | later
    · cases same
      simpa only [slot] using cur.observed
    · exact tail _ _ later

theorem Aligned.caller (h : Aligned (passing args entry d) s t) : Aligned d s t := (passed _ h).1

theorem Aligned.gather (h : Aligned (passing args entry d) s t) :
    Aligned entry (args.map (fun i => s[i]!)).toArray (args.map (fun i => t[i]!)).toArray := by
  refine ⟨by simp,fun j => ?_⟩
  simp only [List.getElem?_toArray,List.getElem?_map]
  cases lookup : args[j]? with
  | none => exact .none
  | some i => exact (passed _ h).2 _ _ (indexed.mpr lookup)

theorem Aligned.park (h : Aligned (parked args d) s t) : Aligned d (moveArgs s args) (moveArgs t args) := by
  induction args generalizing s t with
  | nil => exact h
  | cons i tail ih =>
    apply ih
    exact write h.size (fun j ne => by simpa [parked,ne] using h.cell j) .none

private theorem restore (xs : List (Nat × Nat)) (h : Aligned d s t)
    (value : ∀ i j, (i,j) ∈ xs → CellBits (d i) (u : Slots)[j]! (v : Slots)[j]!) :
    Aligned d (xs.foldl (fun s (i,j) => s.set! i u[j]!) s) (xs.foldl (fun t (i,j) => t.set! i v[j]!) t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons p tail ih =>
    exact ih (h.reset (value _ _ (.head _))) (fun i j mem => value i j (.tail _ mem))

theorem Aligned.returned (saved : Aligned d s t) (reply : Aligned (returning args d) u v) :
    Aligned d (restoreArgs s args u) (restoreArgs t args v) := by
  refine restore _ saved (fun i j mem => ?_)
  have here := indexed.mp mem
  simpa [returning,here,slot] using reply.cell j

theorem Aligned.parents (views : List (Nat × ByteView)) (h : Aligned d s t) :
    Aligned d (restoreParents views s) (restoreParents views t) := by
  induction views generalizing s t with
  | nil => exact h
  | cons _ _ ih => exact ih (h.reset CellBits.same)

private theorem view (h : Aligned d s t) : initialView s = initialView t := by
  funext source
  cases source with
  | literal _ => rfl
  | input i =>
    have eq := h.cell i
    simp only [initialView]
    generalize s[i]?.join = a, t[i]?.join = b at *
    cases eq with
    | none => rfl
    | some r => cases r <;> rfl

private theorem append (h : Aligned d s t) (xs : Slots) : Aligned d (s ++ xs) (t ++ xs) := by
  refine ⟨by simp [h.size],fun i => ?_⟩
  by_cases lo : i < s.size
  · rw [Array.getElem?_append_left lo,Array.getElem?_append_left (h.size ▸ lo)]
    exact h.cell i
  · have hi := Nat.le_of_not_gt lo
    rw [Array.getElem?_append_right hi,Array.getElem?_append_right (h.size ▸ hi),h.size]
    exact CellBits.same

theorem Aligned.entered (h : Aligned d s t) (q : CheckedProc) :
    Aligned d (entrySlots q s) (entrySlots q t) := by
  let init := fun (get : ByteSource → Option ByteView) (l : Slot) => (l.byteSource.bind get).map Value.byteView
  change Aligned d (s ++ q.decl.locals.toArray.map (init (initialView s))) (t ++ q.decl.locals.toArray.map (init (initialView t)))
  rw [view h]
  exact append h _

end ViveProofs.Optimization.BitDemand
