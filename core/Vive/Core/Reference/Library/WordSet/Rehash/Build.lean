-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Supply.Links
import Vive.Core.Reference.Library.WordSet.Alloc.Model

/-! Rehash visits old slots in increasing physical order, skips
    holes and prepends each resident to its new bucket. The
    resulting sparse owner is dense and retains resident order. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

def add (t : Table K) (w : Option K) := match w with | none => t | some k => Supply.table t k true
def build (t : Table K) : Cells K → Table K
  | [] => t
  | w::rest => build (add t w) rest
structure Building (t : Table K) (rest : Cells K) : Prop where
  valid : t.Valid
  dense : t.holes=[]
  room : t.top+(values rest).length ≤ t.cap
  distinct : (t.items++values rest).Nodup
variable {t : Table K} {xs : Cells K}

theorem starts (h : t.Valid) (n : Nat) (fit : n≤limit) (le : t.len≤n) (id) :
    Building (Table.blank n id) t.slots :=
  ⟨Table.initial fit id,rfl,by change 0+t.len≤n; omega,h.unique⟩
theorem Building.spare (v : Building t (some k::xs)) : t.top<t.cap := by
  have le : t.top+((values xs).length+1)≤t.cap := v.room
  omega
theorem Building.fresh (v : Building t (some k::xs)) : k∉t.items :=
  fun e => (List.pairwise_append.mp v.distinct).2.2 k e k (.head _) rfl
@[simp] theorem cap_add (t : Table K) (w) : (add t w).cap = t.cap := by cases w <;> simp [add]
theorem Building.extent (v : Building t (some k::xs)) : (add t (some k)).top=t.top+1 := by
  rw [add,Supply.top v.valid,if_pos v.dense]
theorem Building.slots (v : Building t (some k::xs)) : (add t (some k)).slots=t.slots++[some k] := Supply.endSlot _ v.dense ..
theorem Building.items (v : Building t (some k::xs)) : (add t (some k)).items=t.items++[k] := Supply.endItem _ v.dense ..
theorem Building.next (v : Building t (w::xs)) : Building (add t w) xs := by
  cases w with
  | none => exact ⟨v.valid,v.dense,v.room,v.distinct⟩
  | some k =>
    have le : t.top+((values xs).length+1)≤t.cap := v.room
    refine ⟨Supply.valid v.valid (.inr v.spare) v.fresh,?_,?_,?_⟩
    · rw [add,Supply.holes,v.dense]; rfl
    · rw [v.extent,cap_add]; omega
    · rw [v.items,List.append_assoc]; exact v.distinct
theorem Building.finish (h : Building t xs) : Building (build t xs) [] := by
  induction xs generalizing t with
  | nil => exact h
  | cons _ _ ih => exact ih h.next
@[simp] theorem size (t : Table K) (xs) : (build t xs).cap=t.cap := by
  induction xs generalizing t <;> simp_all [build]
theorem copied (h : Building t xs) : (build t xs).items=t.items++values xs := by
  induction xs generalizing t with
  | nil => simp [build]
  | cons a xs ih =>
    rw [build,ih h.next]
    cases a
    · rfl
    · rw [h.items,List.append_assoc]; rfl
theorem order (h : Building t xs) : (build t xs).slots=t.slots++(values xs).map some := by
  induction xs generalizing t with
  | nil => simp [build]
  | cons a xs ih =>
    rw [build,ih h.next]
    cases a
    · rfl
    · rw [h.slots,List.append_assoc]; rfl

end Vive.Core.Reference.Library.WordSet.Rehash
