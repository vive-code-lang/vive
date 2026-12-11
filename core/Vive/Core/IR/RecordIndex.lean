-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.IR.Lookup
import Vive.Core.IR.Record

namespace Vive.Core

/-- A batch of record queries shares the first declaration of each name. -/
abbrev RecordIndex (rs : List Record) :=
  {get : String → Option Record // ∀ n, get n = rs.find? (·.name == n)}

abbrev RecordIndex.direct (rs : List Record) : RecordIndex rs :=
  ⟨findDecl? rs Record.name, findDecl?_eq rs Record.name⟩

@[noinline] def RecordIndex.prepare (rs : List Record) : Thunk (RecordIndex rs) :=
  Thunk.mk fun _ => ⟨(Analysis.NameIndex.first Record.name rs).get, fun _ => rfl⟩

theorem RecordIndex.lookup_eq (index : RecordIndex rs) : index.val = findDecl? rs Record.name :=
  funext fun name => (index.property name).trans (findDecl?_eq rs Record.name name).symm

end Vive.Core
