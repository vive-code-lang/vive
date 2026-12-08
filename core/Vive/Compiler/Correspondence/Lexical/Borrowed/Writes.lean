-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports
import Vive.Core.Reference.ByteRegion

/-! A write records one region, absolute byte index, and value. A
    sequence of such writes can be replayed against any memory.
    Matching bytes on an area still match after the same writes. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed
namespace Writes

abbrev Area := Nat → Nat → Prop
def inside (a b : Area) := ∀ r i, a r i → b r i
def apart (a b : Area) := ∀ r i, a r i → ¬b r i
def byte (m : Memory) (r i : Nat) := (m.regions[r]?).bind (fun v => v.data[i]?)
def agree (a : Area) (m n : Memory) := ∀ r i, a r i → byte m r i = byte n r i

theorem get (m : Memory) (r i : Nat) : m.regions[r]![i]! = (byte m r i).getD 0 := by
  have array (b : ByteArray) (i : Nat) : b[i]! = b.data[i]! := by
    cases b with
    | mk xs =>
      by_cases h : i < xs.size
      · rw [getElem!_pos (ByteArray.mk xs) i h,getElem!_pos xs i h]
        rfl
      · rw [getElem!_neg (ByteArray.mk xs) i h,getElem!_neg xs i h]
  rw [array]
  simp only [byte,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  cases m.regions[r]? with
  | some s => rfl
  | none =>
    change ((#[] : Array UInt8)[i]?).getD _ = _
    simp; rfl

structure Change where
  region : Nat
  position : Nat
  value : UInt8
  deriving Repr, DecidableEq

def Change.apply (w : Change) (m : Memory) :=
  putByte ⟨w.region,w.position,1⟩ m 0 w.value

theorem Change.cell (w : Change) (m : Memory) (r i : Nat) :
    byte (w.apply m) r i = if w.region = r ∧ w.position = i then (byte m r i).map (fun _ => w.value) else byte m r i := by
  simp only [byte,apply,putByte,ByteRegion.set,ByteRegion.get_stored]
  by_cases same : w.region = r
  · subst r
    by_cases has : w.region < m.regions.size
    · by_cases eq : w.position = i
      · subst i
        by_cases fit : w.position < m.regions[w.region].data.size <;>
          simp [has,fit,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,ByteArray.set!]
        have none_ : m.regions[w.region].data[w.position]? = none := Array.getElem?_eq_none (by omega)
        simp [Array.setIfInBounds,fit,none_]
      · simp [eq,has,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,ByteArray.set!]
    · have none_ : m.regions[w.region]? = none := Array.getElem?_eq_none (by omega)
      simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,has,none_]
  · simp [same,Array.set!_eq_setIfInBounds]

abbrev Edits := List Change
def replay (changes : Edits) (m : Memory) := changes.foldl (fun x w => w.apply x) m
def confined (a : Area) (xs : Edits) := ∀ x ∈ xs, a x.region x.position

@[simp] theorem no_edits : replay [] m = m := rfl
@[simp] theorem first_edit : replay (x::xs) m = replay xs (x.apply m) := rfl
@[simp] theorem replay_append : replay (xs++ys) m = replay ys (replay xs m) := List.foldl_append

theorem same (ok : agree a m n) (xs : Edits) : agree a (replay xs m) (replay xs n) := by
  induction xs generalizing m n with
  | nil => exact ok
  | cons c _ ih =>
    apply ih
    intro r i h
    rw [Change.cell,Change.cell,ok r i h]

theorem other (owned : confined a xs) (out : ¬a r i) : byte (replay xs m) r i = byte m r i := by
  induction xs generalizing m with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp owned
    rw [first_edit,ih tail,Change.cell,if_neg]
    rintro ⟨rfl,rfl⟩; exact out head

theorem disjoint (owned : confined a xs) (free : apart b a) : agree b m (replay xs m) :=
  fun r i hr => (other owned (free r i hr)).symm

end Writes
end Borrowed

end Vive.Compiler.Correspondence.Lexical
