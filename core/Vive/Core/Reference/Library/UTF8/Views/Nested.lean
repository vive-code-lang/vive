-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Ranges
import Vive.Core.Reference.Library.UTF8.Views.Borrow

/-! Rebasing a successful substring changes the two anchored
    endpoints and retains the source, including its nonzero
    backing offset. Character validity composes through rebasing. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

open Collection
open Plan (left right)
def range (r : Input) (lo hi : Nat) := {r with scalar := fun k =>
  if k="start" then lo.toUInt64 else if k="stop" then hi.toUInt64 else r.scalar k}
def rebase (r : Input) (i j : Nat) := range r (location r i) (location r j)
variable {f : Form} {r : Input}
@[simp] theorem unchanged : bytes f (range r i j)=bytes f r := by cases f <;> rfl
@[simp] theorem length_range : total f (range r i j)=total f r := rfl
@[simp] theorem source_range : value (range r i j) (Plan.holder f)=value r (Plan.holder f) := by cases f <;> rfl
@[simp] theorem key : value (range r i j) Plan.view=token i j := rfl
@[simp] theorem first_ (h : i<2^64) : index (range r i j) left=i := UInt64.toNat_ofNat_of_lt' h
@[simp] theorem last_ (h : j<2^64) : index (range r i j) right=j := UInt64.toNat_ofNat_of_lt' h
theorem fitted (a : edge f r i) (b : edge f r j) (order : i≤j) (h : bounded f r) : Fits f (range r i j) := by
  have lo := Nat.lt_of_le_of_lt a.fits h
  have hi := Nat.lt_of_le_of_lt b.fits h
  refine ⟨h,?_,?_,?_⟩
  · rw [first_ lo,last_ hi]; exact order
  · rw [first_ lo]; simpa [edge] using a
  · rw [last_ hi]; simpa [edge] using b
theorem Fits.nested (v : Fits f r) (a : admits f r i j) : Fits f (rebase r i j) :=
  fitted a.2.1.2 a.2.2.2 (Nat.add_le_add_left a.1 _) v.bound
theorem nested_data (v : Fits f r) (a : admits f r i j) :
    sequence f (rebase r i j)=next (sequence f r) i ∧ count (rebase r i j)=j-i := by
  have lo : location r i<2^64 := Nat.lt_of_le_of_lt a.2.1.2.fits v.bound
  have hi : location r j<2^64 := Nat.lt_of_le_of_lt a.2.2.2.fits v.bound
  unfold rebase sequence count
  rw [unchanged,first_ lo,last_ hi,next_more]; simp [location]; omega
def full (f : Form) (r : Input) := range r 0 (total f r)
theorem valid.full (h : valid f r) (v : bounded f r) : Fits f (Views.full f r) :=
  fitted h.start (.inl rfl) (Nat.zero_le _) v
def Borrow.source (req : Request) : Input :=
  let s : Input := {mem:=req.mem,policy:=req.policy}
  s.bind Plan.raw req.view
theorem Borrow.source_data (req : Request) : bytes .borrowed (source req)=req.data := by
  change Bytes.byte req.mem ((source req).store Plan.raw)=_
  simp only [source,Input.bound]; rfl
theorem Borrow.source_len (req : Request) : total .borrowed (source req)=req.len := by
  change Store.len ((source req).store Plan.raw)=_; simp [source]; rfl
theorem Borrow.fitted (req : Request) (h : (Borrow.spec req).ok) :
    Fits .borrowed (full .borrowed (source req)) ∧ valid .borrowed (source req) := by
  have clean : valid .borrowed (source req) := by
    rw [valid,source_data,source_len]; exact (accepts req).mp h
  exact ⟨clean.full (by rw [bounded,source_len]; exact req.sized),clean⟩
end Views

end Vive.Core.Reference.Library.UTF8
