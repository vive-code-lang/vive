-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.IR.Lookup
import Vive.Core.IR.ProcInstance

namespace Vive.Core

abbrev InstanceNames.Rows := List (ProcInstance × String)

/-- Preserve discovery order for diagnostic clients and first-match lookup
    when translating calls, callbacks and additional roots. -/
structure InstanceNames where
  entries : InstanceNames.Rows
  index : Analysis.Associations ProcInstance String
  first : ∀ i, index.lookup i = entries.lookup i

def InstanceNames.build (entries : InstanceNames.Rows) : InstanceNames :=
  ⟨entries, .ofList entries, fun _ => rfl⟩

abbrev InstanceNames.lookup (names : InstanceNames) (i : ProcInstance) := names.entries.lookup i

theorem InstanceNames.lookup_build (entries) (i) :
    (InstanceNames.build entries).lookup i = entries.lookup i := rfl

@[inline] private def InstanceNames.indexed (names : InstanceNames) (i : ProcInstance) := names.index.lookup i

@[csimp] private theorem InstanceNames.lookup_eq : InstanceNames.lookup = InstanceNames.indexed :=
  funext fun names => funext fun i => (names.first i).symm

namespace InstanceNames

/-- A reused graph retains its source names. In a specialized graph,
    only an assigned symbol identifies a source instance. -/
def instanceOf (named : Rows) (symbol : String) : Option ProcInstance :=
  if named.isEmpty then some ⟨symbol,[]⟩
  else (findDecl? named Prod.snd symbol).map Prod.fst

def symbolOf (named : Rows) (i : ProcInstance) : Option String :=
  if named.isEmpty then if i.types.isEmpty then some i.name else none
  else named.lookup i

def reader (named : Rows) : Analysis.NameIndex (Option ProcInstance) :=
  if named.isEmpty then ⟨fun n => some ⟨n,[]⟩⟩ else
  let bySymbol := Analysis.Associations.indexBy Prod.snd Prod.fst named
  ⟨fun n => bySymbol[n]?⟩

theorem reader_eq (named : Rows) (n : String) :
    (reader named).get n = instanceOf named n := by
  unfold reader instanceOf
  split <;> simp [Analysis.Associations.lookup_indexBy,findDecl?_eq]

/-- Describe generated workers by their own symbol. -/
def originals (named : Rows) : Analysis.NameIndex ProcInstance :=
  let origins := reader named
  ⟨fun n => (origins.get n).getD ⟨n,[]⟩⟩

end InstanceNames
end Vive.Core
