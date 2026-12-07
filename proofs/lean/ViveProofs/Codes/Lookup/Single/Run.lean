-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Scan
import ViveProofs.Codes.Lookup.Run

namespace ViveProofs.Codes.Lookup.Single
open Vive.Core Reference

variable (k : Kernel p q byLength) (a : Input)

theorem Kernel.verify (row : UInt64) (member : row ∈ k.rows.words.toList)
    (s : Locals) : Ends k a (k.confirmPC 5) (candidate k.mode s a.n row) (k.toLayout.answer row a.data) := by
  cases byLength
  all_goals
    let t := k.toLayout
    let base := (t.start row).toNat
    have len : a.data.length = a.n.toNat := by simp [Input.data,a.size]
    have route : t.answer row a.data =
        (if a.n = t.size row then t.result row a.data 0 else none) := by
      unfold Layout.answer Layout.result
      rw [len]
      by_cases same : a.n = t.size row
      · simp [same]
      · have distinct : (t.size row).toNat ≠ a.n.toNat := fun eq => same (UInt64.toNat_inj.mp eq.symm)
        simp only [same,distinct,false_and,↓reduceIte]
    change Ends k a _ _ (t.answer row a.data)
    rw [route]
    refine k.write (k.finishAt 5) (k.reg 1) (t.size row) rfl ?_
    refine k.require a (k.finishAt 6) (a.n = t.size row) rfl (fun miss => if_neg miss) ?_
    intro same
    rw [if_pos same]
    have bound : base + a.len < UInt64.size := by
      have h := k.bound row member
      change base + (t.size row).toNat < UInt64.size at h
      rwa [←same,a.size] at h
    have pos : base.toUInt64 = t.start row := by simp [base]
    refine k.write (k.finishAt 7) 12 base.toUInt64 ?_ ?_
    · rw [pos]; rfl
    refine k.write (k.finishAt 8) 13 (base+a.len).toUInt64 ?_ ?_
    · rw [show (base+a.len).toUInt64 = base.toUInt64 + a.n from UInt64.ofNat_add ..]; rfl
    refine k.write (k.finishAt 9) 14 0 rfl ?_
    exact k.rebase a (k.compare a row bound 0 (by omega)) rfl

theorem Kernel.run : Returns p q a (k.toLayout.find? a.data) := by
  let empty : Locals := fun _ => none
  have start : Ends k a 0 empty (k.toLayout.find? a.data) := by
    unfold Layout.find?
    refine k.directory a ?_ ?_ empty
    · intro h; rw [h]; rfl
    intro d hit
    rw [hit]
    change ∀ v, Ends k a (selectorPC k.mode) (selected k.mode v a.n (k.toLayout.last a.n) d)
      ((k.toLayout.probe? a.data d).bind (fun row => k.toLayout.answer row a.data))
    refine k.lookup a d ?_ ?_
    · intro h; rw [h]; rfl
    intro row chosen
    rw [chosen]
    exact k.verify a row (Layout.member chosen)
  have init : answer a.view none ++ Array.replicate (localCount k.mode) none = slots k.mode a empty := by
    apply Array.toList_inj.mp
    cases byLength <;> simp [answer,slots,localCount,List.replicate_succ,empty]
  unfold Returns Machine.frame
  rw [entry_vacant_locals k.form.vacant,init]
  exact start

end ViveProofs.Codes.Lookup.Single
