-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Settle.Code

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Settle

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {spec : SettleSpec} {policy : Value} {cap : Nat}
  {projection : StructuralKeys.Plan} (g : Layout p q) (method_ : Instance p g.method_.proc pol policy projection spec)

include g in
private theorem finished (yes : Bool) :
    PC p pol q 1 m (state cap policy #[] yes) (result cap policy spec #[] m yes) := by
  let t := (state cap policy #[] yes).set 0 none
  refine At.advance (g.body.site 1) (ok := false) (t := state cap policy #[] yes) (after := m) rfl ?_
  refine At.advance (g.body.site 7) (ok := true) (t := t) (after := empty cap m) rfl ?_
  refine At.eq (g.body.site 8) (bit yes) rfl ?_ ?_
  · intro ok
    have eq : yes = true := by cases yes <;> simp_all [bit]
    exact At.finish (g.body.site 9) (args cap policy none) rfl ⟨[],by simp [eq],rfl,.done⟩
  · intro no
    have eq : yes = false := by cases yes <;> simp_all [bit]
    exact At.finish (g.body.site 10) (args cap policy none) rfl ⟨[],by simp [eq],rfl,.done⟩

include method_ in
private theorem loop (xs : Storage) (ready : Ready projection xs) (m : Memory) (yes : Bool) :
    PC p pol q 1 m (state cap policy xs yes) (result cap policy spec xs m yes) := by
  by_cases nil_ : xs.size = 0
  · have eq : xs = #[] := Array.eq_empty_of_size_eq_zero nil_
    rw [eq]
    exact finished g yes
  obtain ⟨ys,k,eq,ok_,live⟩ := ready.last nil_
  obtain ⟨_,answer,next_,call,post⟩ := method_ k m live
  have rest := loop ys ok_ next_ (yes && answer)
  have tail : PC p pol q 1 next_ (state cap policy ys (yes && answer)) (result cap policy spec xs m yes) := by
    refine rest.weaken ?_
    intro ok slots last r
    obtain ⟨rs,ret,held,receipt⟩ := r
    refine ⟨answer::rs,by simpa [Bool.and_assoc] using ret,held,?_⟩
    rw [eq]; exact .next post receipt
  rw [eq] at tail ⊢
  let unpacked := ((state cap policy ys yes).set 3 (some k)).set 4 (some (.record []))
  refine take (g.body.site 1) (cap := cap) (xs := ys) (item := pair k) rfl ?_
  refine At.advance (g.body.site 2) (ok := true) (t := unpacked) (after := m) rfl ?_
  refine Natural.dropPolicy (g.body.site 3) rfl ?_
  refine At.call g.method_ (g.body.site 4) (·.set 3 none) call rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  cases answer with
  | true => rw [Bool.and_true] at tail; exact tail
  | false =>
    rw [Bool.and_false] at tail
    exact At.write (g.body.site 5) 5 0 rfl (At.jump (g.body.site 6) tail)
termination_by xs.size
decreasing_by rw [eq,Array.size_push]; omega

include method_ in
theorem worker (ready : Ready projection xs) : ∃ fuel rs after, Returns p pol fuel (Machine.frame q (args cap policy xs))
    m (rs.all id) (args cap policy none) after ∧ Replies cap spec xs m rs after := by
  have out : Produces p pol (Machine.frame q (args cap policy xs)) m (result cap policy spec xs m true) := by
    refine Produces.start g.body (n := 6) (s := base cap policy xs) ?_ rfl
    exact At.write (g.body.site 0) 5 1 rfl (loop g method_ xs ready m true)
  obtain ⟨_,_,_,after,ran,rs,rfl,rfl,more⟩ := out
  exact ⟨_,rs,after,ran,more⟩

end Settle

end ViveProofs.Libraries.Resident.Cached
