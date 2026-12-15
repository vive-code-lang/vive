-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Core.IR.Program
import Vive.Source.Exports.Labels

namespace Vive.Compiler.Entries
open Core

private def localName (d : Proc) := Identifier.short d.sourceName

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
  (files.exports.getD file {}).callableNames

def labelsIn (files : Source.Files) (file : String) :=
  files.callableLabels (files.exports.getD file {})

/-- Traverse workers in declaration order and their public aliases in name order. -/
def publicNames (labels : Option Source.LabelIndex) (q : CheckedProc) : List String :=
  if q.decl.isPrivate then [] else
    match labels with
    | some index => index.spellings q.decl.name
    | none => [q.decl.name]

/-- A query can inspect local helpers. An imported worker must be published
    by the root, which may expose it under a different name. -/
def inFile (p : Checked) (file name : String) (members : Source.Symbols := {})
    (scopes : Std.HashMap String Source.FileNames := {}) : Result String := do
  let own? := fun origin label => scopes[origin]?.bind fun s => s.own.procedures[label]?
  if let some key := members[name]? <|> own? file name then
    if (p.findProc? key).isSome then return key
    -- ExclusiveSlices.Group.members places the bounded worker before
    -- its adapters. They all keep the origin and authored name.
    if let some q := p.procs.find? fun q =>
        !q.decl.childWindows.isEmpty && own? q.decl.origin q.decl.sourceName == some key then
      return q.decl.name
  if let some q := p.findProc? name then
    unless q.decl.origin == file || (!q.decl.isPrivate && members.values.contains name) do
      throw s!"procedure '{name}' is outside the public interface of '{file}'"
    return name
  select (p.procs.filter (·.decl.origin == file)) file name

/-- Named queries can inspect private projections of a visible declaration. -/
def inspectFile (p : Checked) (files : Source.Files) (file : String) : String → Result String :=
  let members := published files file
  fun name => inFile p file name members files.names

end Vive.Compiler.Entries
