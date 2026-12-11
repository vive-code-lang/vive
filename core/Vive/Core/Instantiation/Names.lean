-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees

namespace Vive.Core

/-- Preserve discovery order for diagnostic clients and first-match lookup
    when translating calls, callbacks and additional roots. -/
structure InstanceNames where
  entries : List (ProcInstance × String)
  index : Std.HashMap ProcInstance String
  first : ∀ i, index[i]? = entries.lookup i

def InstanceNames.build (entries : List (ProcInstance × String)) : InstanceNames :=
  let index := entries.foldr (fun (i,n) m => m.insert i n) ({} : Std.HashMap ProcInstance String)
  ⟨entries, index, fun i => by
    unfold index
    induction entries with
    | nil => simp
    | cons row rest ih =>
      obtain ⟨k,n⟩ := row
      by_cases same : i = k
      · subst k; simp
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same, Std.HashMap.getElem?_insert, Ne.symm same, ih]⟩

abbrev InstanceNames.lookup (names : InstanceNames) (i : ProcInstance) := names.entries.lookup i

theorem InstanceNames.lookup_build (entries) (i) :
    (InstanceNames.build entries).lookup i = entries.lookup i := rfl

@[inline] private def InstanceNames.indexed (names : InstanceNames) (i : ProcInstance) := names.index[i]?

@[csimp] private theorem InstanceNames.lookup_eq : InstanceNames.lookup = InstanceNames.indexed :=
  funext fun names => funext fun i => (names.first i).symm

end Vive.Core
