-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Source.Module.Files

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

/-- Include table readers alongside named procedures. Both have checked workers. -/
def published (files : Source.Files) (file : String) : Source.Symbols :=
  let members := files.exports.getD file {}
  members.procedures.insertMany members.tables

/-- Traverse workers in declaration order and their public aliases in name order. -/
def publicNames (published : Source.Symbols) : CheckedProc → List String :=
  let names := published.fold (fun index label key =>
    index.alter key (fun labels => some (label :: labels.getD []))) ({} : Std.HashMap String (List String))
  fun q => if q.decl.isPrivate then [] else (names.getD q.decl.name []).mergeSort

/-- A query can inspect local helpers. An imported worker must be published
    by the root, which may expose it under a different name. -/
def inFile (p : Checked) (file name : String) (members : Source.Symbols := {}) : Result String := do
  if let some key := members[name]? then
    if (p.findProc? key).isSome then return key
  if let some q := p.findProc? name then
    unless q.decl.origin == file || !(publicNames members q).isEmpty do
      throw s!"procedure '{name}' is outside the public interface of '{file}'"
    return name
  select (p.procs.filter (·.decl.origin == file)) file name

end Vive.Compiler.Entries
