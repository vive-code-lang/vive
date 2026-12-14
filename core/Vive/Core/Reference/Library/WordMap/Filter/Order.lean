-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Chain
import Vive.Core.Reference.Library.SetScan.Visit

/-! Rotate the table around a vacancy. A logical offset in this row
    determines a physical bucket, even for a cluster crossing zero. -/
namespace Vive.Core.Reference.Library.WordMap.Filter
variable {K : Type}
def row (t : Table K) (cut : Nat) := t.cells.toList.drop cut ++ t.cells.toList.take cut
def contents (t : Table K) (cut from_ : Nat) := ((row t cut).drop from_).filterMap id

theorem order (t : Table K) (cut) : (row t cut).Perm t.cells.toList := by
  unfold row;simpa using (List.perm_append_comm (l₁:=t.cells.toList.drop cut) (l₂:=t.cells.toList.take cut))
@[simp] theorem size (t : Table K) (b) : (row t b).length=t.width := by
  rw [(order t b).length_eq];rfl
theorem get {t : Table K} (hb : b<t.width) (hi : i<t.width) :
    (row t b)[i]?.join=t.at? (after t.width b i) := by
  unfold row after Table.at?
  split
  · rename_i h
    have lt : i<(t.cells.toList.drop b).length := by simp [Table.width] at *;omega
    rw [List.getElem?_append_left lt,List.getElem?_drop,Array.getElem?_toList]
  · rename_i h
    have le : (t.cells.toList.drop b).length≤i := by simp [Table.width] at *;omega
    have j : i-(t.cells.toList.drop b).length=b+i-t.width := by simp [Table.width] at *;omega
    rw [List.getElem?_append_right le,j,List.getElem?_take_of_lt (by omega),Array.getElem?_toList]

theorem whole {t : Table K} (hb : b<t.width) (h : t.at? b=none) :
    (contents t b 1).Perm t.entries := by
  have at_ := get hb (i:=0) (by omega)
  simp only [after,Nat.add_zero,if_pos hb,h] at at_
  have perm := (order t b).filterMap id
  unfold contents Table.entries
  cases e:row t b with
  | nil => simpa [e] using perm
  | cons v vs =>
    rw [e] at at_ perm
    change v=none at at_
    subst v;exact perm

def last (t : Table K) : Nat → Nat
  | 0 => 0
  | i+1 => if (t.at? i).isSome then last t i else i

def Vacancy (t : Table K) (b n : Nat) :=
  b<n ∧ t.at? b=none ∧ ∀ i, b<i → i<n → (t.at? i).isSome
theorem vacant {t : Table K} {n} (h : ∃ i<n, t.at? i=none) : Vacancy t (last t n) n := by
  induction n with
  | zero => obtain ⟨_,lt,_⟩ := h;omega
  | succ n ih =>
    rw [last];split
    · rename_i used
      obtain ⟨i,lt,no⟩ := h
      have ne : i≠n := by intro e;subst i;rw [no] at used;contradiction
      obtain ⟨a,b,c⟩ := ih ⟨i,by omega,no⟩
      refine ⟨by omega,b,fun j low high => ?_⟩
      by_cases end_ : j=n
      · rw [end_];exact used
      · exact c j low (by omega)
    · rename_i hole
      exact ⟨by omega,by simpa using hole,by intros;omega⟩
end Vive.Core.Reference.Library.WordMap.Filter
