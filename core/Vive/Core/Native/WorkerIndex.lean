-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations

namespace Vive.Core.Native

variable {α κ : Type} [BEq κ] [Hashable κ]

/-- Calls in a C translation unit identify workers by source name and
    emitted symbol. A view worker also includes its entry conditions
    in the key. The first match in discovery order wins. -/
structure WorkerIndex (key : α → κ) (members : List α) where
  table : Std.HashMap κ α
  first : ∀ target, table[target]? = members.find? (fun row => key row == target)

variable [LawfulBEq κ]

@[specialize] def WorkerIndex.prepare (key : α → κ) (members : List α) : WorkerIndex key members :=
  ⟨Analysis.Associations.indexBy key id members,by intro target; simp [Analysis.Associations.lookup_indexBy]⟩

/-- Supply the group membership and the full key required by a call proof. -/
@[inline] def WorkerIndex.lookup {key : α → κ} {members : List α} (index : WorkerIndex key members)
    (target : κ) : Option {row // row ∈ members ∧ key row = target} :=
  match hit : index.table[target]? with
  | none => none
  | some row =>
    have first := (index.first target).symm.trans hit
    some ⟨row,List.mem_of_find?_eq_some first,by simpa using List.find?_some first⟩

end Vive.Core.Native
