-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Procedure

/-! A checked literal table has a nonempty bounded number
    of entries, each representable at the declared width.
    Source table construction establishes both properties. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordTable Result)
open Vive.Core.WordTable (maxWord)
open Vive.Core.TableSpec (maxCount checkCount)

def Ready (t : WordTable) :=
  0 < t.words.size ∧ t.words.size ≤ maxCount ∧ ∀ i ∈ t.words.toList, Fits t.width i

theorem check_iff (t : WordTable) : t.check = .ok () ↔ Ready t := by
  have count (k : Result Unit) : (checkCount t.words.size >>= fun _ => k) = .ok () ↔
      0 < t.words.size ∧ t.words.size ≤ maxCount ∧ k = .ok () := by
    simp only [Header.bind_iff,exists_and_right]
    simp [checkCount,pure,Except.pure,throw,and_assoc]
  have good : t.words.all (· ≤ maxWord t.width) = true ↔
      ∀ i ∈ t.words.toList, Fits t.width i := by
    rw [Array.all_eq_true_iff_forall_mem]; simp [fits_iff]
  unfold WordTable.check Ready
  rw [count,←good]
  by_cases full : t.width = .u64
  · have fits := good.mpr (by rw [full]; exact fun v _ => v.toNat_lt)
    simp only [if_pos full,fits,pure,Except.pure]
  simp only [if_neg full]
  cases t.words.all (· ≤ maxWord t.width) <;> simp [bind,Except.bind,pure,Except.pure,throw]

theorem Contents.check (c : Contents t lines) : t.check = .ok () :=
  (check_iff t).mpr ⟨c.2.1,c.2.2,fun _ m => c.1.fits m⟩

end ViveProofs.CoreSyntax.Physical.Tables
