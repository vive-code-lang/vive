-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Refusals
import Vive.Core.Declarations.Linked
import Vive.Core.SourceScope
import Vive.Core.SSA.Signatures

namespace Vive.Compiler.Correspondence.Frame
open Core

private structure Names where
  locals : Std.HashMap (String × String) Proc := {}
  publics : Std.HashMap String Proc := {}

/-- Walking backwards keeps the last declaration of each spelling.
    Restore the local name assigned by ProcedureScope.bind. -/
private def prepend (q : Proc) (names : Names) : Names :=
  let locals := if q.isPrivate then
    let suffix := "@" ++ q.origin
    if q.name.endsWith suffix then names.locals.insertIfNew (q.origin,q.name.dropRight suffix.length) q
    else names.locals
  else names.locals
  ⟨locals,names.publics.insertIfNew q.name q⟩

def archivedScope (procs : List Proc) : ProcedureScope :=
  let names := procs.foldr prepend {}
  {procs,locals := names.locals,publics := names.publics}

abbrev LinkedScope (input : Checked) :=
  {scope : ProcedureScope // scope = archivedScope input.declarations.procs}

/-- A family header precedes the concrete declarations. Extend the
    existing indexes with only those headers, in the same order. -/
def LinkedScope.withFamilies (s : LinkedScope input) (families : List Proc) :
    {scope // scope = archivedScope (families ++ input.declarations.procs)} :=
  match families with
  | [] => s
  | fs =>
    let names := fs.foldr prepend ⟨s.val.locals,s.val.publics⟩
    ⟨{procs := fs ++ s.val.procs,locals := names.locals,publics := names.publics},by
      simp [names,s.property,archivedScope,List.foldr_append]⟩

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
