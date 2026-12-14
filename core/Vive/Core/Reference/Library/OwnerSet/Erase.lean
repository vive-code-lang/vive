-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Erase

/-! Taking a structural match recycles its index and preserves
    the allocation identity of every surviving key. -/
namespace Vive.Core.Reference.Library.OwnerSet.Request
open ContentKey
variable {K : Type} [ContentKey K] [Inhabited K] [DecidableEq K]
variable (r : Request K)

def erase (r : Request K) : Table K := WordSet.erase r.t r.key

theorem remaining (x : K) :
    x∈r.erase.items ↔ x∈r.table.items ∧ ¬same x r.query := by
  unfold erase
  rw [WordSet.erased_members r.valid]
  by_cases live : x∈r.table.items
  · rw [(show Table.Valid r.table from r.invariant).selected_iff live];rfl
  · simp [live]

theorem erased : r.erase.Valid :=
  ⟨WordSet.erased r.valid _,fun a b =>
    (show Table.Valid r.table from r.invariant).distinct ((r.remaining _).mp a).1 ((r.remaining _).mp b).1⟩

theorem missing : r.erase.lookup r.query=none := List.find?_eq_none.mpr fun _ h => ((r.remaining _).mp h).2
end Vive.Core.Reference.Library.OwnerSet.Request
