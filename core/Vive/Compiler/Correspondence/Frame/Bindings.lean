-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Refusals
import Vive.Core.Declarations.Linked
import Vive.Core.SourceScope
import Vive.Core.SSA.Signatures

namespace Vive.Compiler.Correspondence.Frame
open Core

/-- Archived members keep the private names assigned by ProcedureScope.bind.
    Local callers can still use the original spelling in the defining module. -/
def archivedScope (procs : List Proc) : ProcedureScope :=
  let locals := procs.filterMap fun q =>
    let suffix := "@" ++ q.origin
    if q.isPrivate && q.name.endsWith suffix then
      some ((q.origin,q.name.dropRight suffix.length),q)
    else none
  {procs,locals := Std.HashMap.ofList locals,publics := Std.HashMap.ofList (procs.map fun q => (q.name,q))}

abbrev LinkedScope (input : Checked) :=
  {scope : ProcedureScope // scope = archivedScope input.declarations.procs}

/-- Family headers precede concrete procedures in the lexical environment. -/
def LinkedScope.withFamilies (s : LinkedScope input) (families : List Proc) :
    {scope // scope = archivedScope (families ++ input.declarations.procs)} :=
  match families with
  | [] => s
  | fs => ⟨archivedScope (fs ++ s.val.procs),by rw [s.property]; rfl⟩

/-- Lexical lookup and fixed exits belong to the linked source. SSA calls
    must use the signatures of the selected graph. -/
structure Bindings (linked graph : Checked) where
  scope : LinkedScope linked := ⟨_,rfl⟩
  withoutErr : {names // names = linked.withoutErr} := ⟨_,rfl⟩
  calls : {sigs // sigs = SSA.signatures graph.declarations.procs} := ⟨_,rfl⟩

theorem Bindings.unique (b : Bindings linked graph) : b = {} := by
  rcases b with ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
  rfl

end Vive.Compiler.Correspondence.Frame
