-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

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

/-- A file query selects its own declarations and explicit re-exports. -/
def inFile (p : Checked) (file name : String) (exported : CheckedProc → Bool := fun _ => false) :=
  select (p.procs.filter fun q => q.decl.origin == file || exported q) file name

end Vive.Compiler.Entries
