-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Supply.Model

/-! Physical link writes commute at distinct addresses. This
    relates the insertion order and the rehash order to the
    same abstract splice into a bucket. -/
namespace Vive.Core.Reference.Library.WordSet.Supply
variable {K : Type} [Key K]

theorem commute (d : Directory) (ne : p≠q) (u v) : (d.set p u).set q v=(d.set q v).set p u := by
  unfold Directory.set
  congr 1; funext a
  by_cases e : a=p
  · simp [write,e,ne]
  · simp [write,e]
private theorem identity (d : Directory) (p) : d.set p (d.links p)=d := by
  unfold Directory.set; congr 1; funext q
  by_cases e : q=p <;> simp [write,e]
private theorem free (t : Table K) : (base t).dir=t.dir.set vacant (successor t) := by
  unfold successor base
  cases t.holes
  · exact (identity ..).symm
  · rfl
def firstEdit (t : Table K) (w : K) (front : Bool) := t.dir.set (.link (index t)) (value t w front)
def changed (t : Table K) (w : K) (front : Bool) := (firstEdit t w front).set (address t w front) (encode (index t))
def newHead (t : Table K) (w : K) := t.dir.set (home t.cap w) (encode (index t))
def prepend (t : Table K) (w : K) := (newHead t w).set (.link (index t)) (t.links (home t.cap w))

theorem directory (t : Table K) (w : K) (front : Bool) :
    (table t w front).dir=(changed t w front).set vacant (successor t) := by
  let p := address t w front
  have ne : vacant≠p := pred_ne (q:=home t.cap w) (by simp [vacant,home,start]) (Avoid.root _ _)
  have gap : vacant≠.link (index t) := by simp [vacant]
  change (((base t).dir.set (.link (index t)) ((base t).dir.links p)).set p (encode (index t)))=_
  rw [preserves t p (Ne.symm ne),free,commute _ gap,commute _ ne]; rfl

theorem bytes (t : Table K) (w front) : (table t w front).dir.owner=(changed t w front).owner := by rw [directory,Directory.free]
theorem saved (t : Table K) (w front) : (table t w front).links vacant=successor t := by
  change (table t w front).dir.links vacant=_; rw [directory]; simp only [Directory.set,same]
theorem built (t : Table K) (w) : (table t w true).dir.owner=(prepend t w).owner := by
  rw [bytes]; unfold changed firstEdit
  have ne : Addr.link (index t) ≠ address t w true := by simp [address,pre,pred,home,start]
  rw [commute _ ne]; rfl

def dense (s : Cells K) := none∉s
theorem full {t : Table K} (h : t.Valid) (nil : t.holes=[]) : dense t.slots := by
  intro no
  obtain ⟨i,lt,e⟩ := List.getElem_of_mem no
  have k : i∈t.holes := h.hole.mpr (by rw [getElem?_pos t.slots i lt,e])
  rw [nil] at k; contradiction
theorem size (h : dense s) : (values s).length=s.length := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    have k : dense xs := fun m => h (.tail _ m)
    cases a
    · exact False.elim (h (.head _))
    · exact congrArg Nat.succ (ih k)
theorem endSlot (t : Table K) (h : t.holes=[]) (w f) : (table t w f).slots=t.slots++[some w] := by
  change Cells.put t.slots (index t) w=_
  rw [fresh t h,Cells.put,if_pos (show t.top=t.slots.length from rfl)]
theorem endItem (t : Table K) (h : t.holes=[]) (w f) : (table t w f).items=t.items++[w] := by
  simp [Table.items,endSlot _ h]
theorem spare_ (t : Table K) (e : t.holes=[]) : successor t=t.links vacant := by simp [successor,base,e]

end Vive.Core.Reference.Library.WordSet.Supply
