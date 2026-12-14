-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Least
import Vive.Core.Reference.Library.WordSet.Rehash.Account

/-! Reservation asks for the current live count plus an
    additional amount. Insertion on exhausted backing uses
    the fourfold growth step. Both stage the resulting width. -/
namespace Vive.Core.Reference.Library.WordSet.Write
structure Request (K : Type := UInt64) [Key K] [QueryKey K] [DecidableEq K] extends WordSet.Request K where
  additional : UInt64

variable {K : Type} [Key K] [QueryKey K] [DecidableEq K] {r : Request K}

def need (r : Request K) := r.t.len+r.additional.toNat
def within (r : Request K) := need r<2^64
instance (r : Request K) : Decidable (within r) := inferInstanceAs (Decidable (_ < _))
def start (r : Request K) : Growth.Input := ⟨r.t.cap,r.valid.fits,(need r).toUInt64,r.policy,r.mem⟩
def width (insert : Bool) (r : Request K) := if insert then Growth.once true r.t.cap else (start r).width
theorem limit_ (insert : Bool) (r : Request K) : r.t.cap ≤ (width insert r).value ∧ (width insert r).value ≤ limit := by
  cases insert
  · have s := Growth.suits r.t.cap (need r).toUInt64.toNat r.valid.fits; exact ⟨s.1,s.2.1⟩
  · simp only [width,↓reduceIte,Growth.once]; split
    · rename_i h; exact ⟨Nat.le_of_lt (Growth.larger ..),Growth.bounded h⟩
    · exact ⟨Nat.le_refl _,r.valid.fits⟩
def job (insert : Bool) (r : Request K) : Rehash.Input K :=
  ⟨r.t,r.valid,(width insert r).value,Nat.le_trans (Nat.le_trans r.t.length r.valid.extent) (limit_ insert r).1,
    (limit_ insert r).2,r.mem,r.policy⟩
def proposal (insert : Bool) (r : Request K) := (job insert r).result
theorem valid (b) (r : Request K) : (proposal b r).t.Valid := (Rehash.represents _).1
@[simp] theorem items (b) (r : Request K) : (proposal b r).t.items=r.t.items := (Rehash.represents _).2
theorem approved (h : (proposal b r).ok) : (proposal b r).t.cap=(width b r).value := Rehash.success _ h
theorem denied (h : (proposal b r).ok=false) : (proposal b r).t=r.t := Rehash.refused _ h
theorem capacity (h : (width false r).ok) (w : within r) : need r ≤ (width false r).value := by
  let n := (need r).toUInt64.toNat
  have suf := (Growth.suits r.t.cap n r.valid.fits).2.2
  have ok : (Growth.choose r.t.cap n).ok := h
  rw [if_pos ok] at suf
  change n ≤ (width false r).value at suf
  have eq : n=need r := UInt64.toNat_ofNat_of_lt' w
  rwa [eq] at suf
theorem larger (h : (width true r).ok) : r.t.cap < (width true r).value := by
  simp only [width,↓reduceIte,Growth.once] at *
  split at h
  · rw [if_pos (by assumption)]; exact Growth.larger ..
  · contradiction
theorem enough (ok : (width true r).ok) (yes : (proposal true r).ok) :
    let t := (proposal true r).t
    t.holes=[] ∧ t.top<t.cap := by
  let t := (proposal true r).t
  have n := larger ok
  have gt : (job true r).cap≠(job true r).t.cap := Nat.ne_of_gt n
  obtain ⟨slots,free⟩ : t.slots=r.t.items.map some ∧ t.holes=[] := Rehash.packed _ gt yes
  have key : t.top=r.t.len := by simp [Table.top,slots,Table.len]
  have cap : t.cap=(width true r).value := approved yes
  refine ⟨free,?_⟩
  change t.top<t.cap; rw [key,cap]; exact Nat.lt_of_le_of_lt r.valid.inside n

end Vive.Core.Reference.Library.WordSet.Write
