-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Procedure

/-! The table installed by a successful source reader satisfies
    the Core check on its length and every stored word. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordTable Result)
open Vive.Core.WordTable (maxWord)
open Vive.Core.TableSpec (maxCount checkCount)

private theorem scan (xs : List Nat) (f : Nat → Unit → Result (ForInStep Unit))
    (h : ∀ i ∈ xs, f i () = .ok (.yield ())) : forIn xs () f = .ok () := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,h x (.head _)]
    exact ih (fun i m => h i (.tail _ m))

theorem Contents.check (c : Contents t lines) : t.check = .ok () := by
  have len : checkCount t.words.size = .ok () := by simp [checkCount,c.2.1,c.2.2,pure,Except.pure]
  unfold WordTable.check
  rw [len]
  change ((forIn ([:t.words.size] : Std.Range) () _ : Result Unit) >>= fun _ => pure ()) = .ok ()
  rw [Std.Range.forIn_eq_forIn_range',scan]
  · rfl
  intro i valid
  have lt : i < t.words.size := by simpa [List.mem_range',Std.Range.size] using valid
  have member : t.words[i]! ∈ t.words.toList := by
    rw [getElem!_pos t.words i lt]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem lt)
  have small := fits_iff.mp (c.1.fits member)
  simp [small,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Physical.Tables
