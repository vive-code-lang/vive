-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations

namespace Vive.Core.Native

/-- Calls in a C translation unit identify workers by the source name
    and the emitted symbol. The index supplies both facts needed to
    check an invocation, including membership in the discovered group. -/
structure WorkerIndex (key : α → String × String) (members : List α) where
  lookup : (target : String × String) → Option {row // row ∈ members ∧ key row = target}

/-- Preserve the first matching worker in discovery order. -/
def WorkerIndex.prepare (key : α → String × String) (members : List α) : WorkerIndex key members :=
  let index := Analysis.Associations.indexBy key id members
  ⟨fun target =>
    match hit : index[target]? with
    | none => none
    | some row =>
      have first : members.find? (fun x => key x == target) = some row := by
        simpa [index,Analysis.Associations.lookup_indexBy] using hit
      some ⟨row,List.mem_of_find?_eq_some first,by simpa using List.find?_some first⟩⟩

end Vive.Core.Native
