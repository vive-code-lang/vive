-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Layout
import ViveProofs.HostEntry.Binding

/-! The region table has one entry for each external byte value,
    including every nested string. Its index identifies the exact
    input occurrence even when two strings contain equal bytes. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference

inductive Region where
  | bytes (v : ByteArray)
  | text (s : String)

def Region.data : Region → ByteArray
  | .bytes v => v
  | .text s => s.toUTF8

def emissions : HostInput → List Region
  | .bytes v | .mutbytes v => [.bytes v]
  | .text s => [.text s]
  | .record _ xs | .slice xs => xs.flatMap (fun x => emissions x)
  | _ => []

def emitted (xs : List HostInput) := xs.flatMap emissions

def fields (pairs : List (Ty × HostInput)) := emitted (pairs.map Prod.snd)

@[simp] theorem fields_cons (pair : Ty × HostInput) (pairs : List (Ty × HostInput)) :
    fields (pair :: pairs) = emissions pair.2 ++ fields pairs := by simp [fields, emitted]

theorem fields_zip (ts : List Ty) (xs : List HostInput) (size : xs.length ≤ ts.length) :
    fields (ts.zip xs) = emitted xs := by simp only [fields, List.map_snd_zip size]

@[simp] theorem fields_slice (t : Ty) (xs : List HostInput) :
    fields (xs.map (fun x => (t, x))) = emitted xs := by simp [fields, Function.comp_def]

/-- The input tree determines the bytes and ordering, independently of
    the declarations used to check that choice. -/
theorem Binding.emitted (h : Binding rs ty x start val extra) : extra.toList = (emissions x).map Region.data := by
  induction h using Binding.rec (motive_2 := fun pairs _ _ data _ => data.toList = (fields pairs).map Region.data)
  case record n r inputs _ _ _ _ arity _ ih =>
    rw [fields_zip _ _ (by simp [arity])] at ih
    simpa [emissions, HostEntry.emitted] using ih
  case slice ih => simpa [emissions, HostEntry.emitted] using ih
  case nil => rfl
  case cons left right => simp [left, right]
  all_goals simp [emissions, Region.data]

theorem Binding.size (h : Binding rs ty x start val extra) : extra.size = (emissions x).length := by
  simpa using congrArg List.length h.emitted

def Region.issued (r : Resources) (i : Nat) : Region → Prop
  | .text s => r.text ⟨i, 0, s.toUTF8.size⟩
  | .bytes _ => r.bytes i

def Issued (r : Resources) (start : Nat) (rows : List Region) :=
  ∀ (i : Nat) v, rows[i]? = some v → v.issued r (start+i)

theorem Issued.any : Issued Resources.unrestricted n rows := by
  intro _ v _; cases v <;> trivial

theorem Issued.left (h : Issued r n (a ++ b)) : Issued r n a := by
  intro i v hit
  exact h i v (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1, hit])

theorem Issued.right (h : Issued r n (a ++ b)) : Issued r (n + a.length) b := by
  intro i v hit
  simpa only [Nat.add_assoc] using h (a.length+i) v (by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hit])

theorem Issued.one (h : Issued r n [region]) : region.issued r n := h 0 _ rfl

def Origin (rows : List Region) (v : ByteView) (r : Region) :=
  ∃ i, v.region = .stored i ∧ rows[i]? = some r

/-- At entry the string descriptors are exactly the complete UTF-8
    regions in the input. Ordinary descriptors can use the other indices. -/
def context (rows : List Region) : Resources where
  text v := ∃ s, Origin rows v (.text s) ∧ v.start = 0 ∧ v.length = s.toUTF8.size
  bytes i := ∀ s, rows[i]? ≠ some (.text s)
  pool _ _ := False

theorem assigned (rows : List Region) : Issued (context rows) 0 rows := by
  intro i v hit
  simp only [Nat.zero_add]
  cases v
  · exact fun _ same => by cases hit.symm.trans same
  · exact ⟨_, ⟨i,rfl,hit⟩, rfl, rfl⟩

end ViveProofs.HostEntry
