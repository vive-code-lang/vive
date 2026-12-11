-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Surface.ModuleGraph.Capture

namespace Vive.Compiler.Entries
open Core

private def localName (d : Proc) := (d.sourceName.splitOn ".").getLast!

def packageSelector (identity : String) (d : Proc) : String :=
  let root := identity ++ "/"
  let file := if d.origin.startsWith root then d.origin.drop root.length else d.origin
  file ++ "::" ++ localName d

/-- Resolve only members the caller can see. An exact worker or authored
    name takes precedence over a short name shared by several modules. -/
def select (members : List CheckedProc) (scope name : String)
    (selector : Proc → String := Proc.name) : Result String := do
  if let some q := members.find? (·.decl.name == name) then return q.decl.name
  let authored := members.filter (·.decl.sourceName == name)
  let candidates := if !authored.isEmpty then authored else
    members.filter fun q => localName q.decl == name || selector q.decl == name
  match candidates with
  | [q] => return q.decl.name
  | [] => throw s!"unknown procedure '{name}' in {scope}"
  | _ =>
    let choices := candidates.map fun q => selector q.decl
    let choices := if choices.eraseDups.length == choices.length then choices
      else candidates.map (·.decl.name)
    throw s!"ambiguous procedure '{name}' in {scope}, select one of {String.intercalate ", " choices}"

/-- A Surface import can share the root's physical module. Its worker
    retains the defining file, which scopes an unqualified source name. -/
def inFile (p : Checked) (file name : String) (linked? : Option Surface.Frontend.LinkedModule := none)
    (exported : CheckedProc → Bool := fun _ => false) :=
  let local_ := fun (d : Proc) =>
    let authored := linked?.bind (·.authoredNames[d.name]?)
    d.origin == file && (d.name == name || authored.all (·.1 == file))
  select (p.procs.filter fun q => local_ q.decl || exported q) file name

end Vive.Compiler.Entries
