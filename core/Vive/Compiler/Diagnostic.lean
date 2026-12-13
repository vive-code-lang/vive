-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files

namespace Vive.Compiler.Diagnostic

/-- Translate marked linker keys and quoted type names without rewriting prose. -/
def render (names : Source.Symbols) (message : String) : String := Id.run do
  if names.isEmpty then return message
  let linked := fun key : String =>
    (key.dropPrefix? Core.TypeExpr.parameterPrefix).elim (names.getD key key) Substring.toString
  let mut out := ""
  let mut word := ""
  for c in message.toList do
    if word.isEmpty then
      if c == '#' || c == '“' then word := String.singleton c else out := out.push c
    else if c == '”' && word.front == '“' then
      let key := word.drop 1
      out := out ++ names.getD key (word.push c)
      word := ""
    else if c.isAlphanum || c == '_' || c == '-' || (c == '`' && word == "#") then
      word := word.push c
    else
      out := (out ++ linked word).push c
      word := ""
  return out ++ linked word

/-- Give each remaining nominal its source spelling. Qualify private
    names only when another declaration would look the same. -/
def localNominals (files : Std.HashMap String Source.FileNames) (visible known : Source.Symbols) :
    Source.Symbols := Id.run do
  let mut names := known
  let mut hidden : Std.HashMap String (List (String × String)) := {}
  for (provider,scope) in files do
    for (label,key) in scope.own.nominals do
      unless names.contains key do
        hidden := hidden.alter label fun prior => some ((provider,key) :: prior.getD [])
  for (label,owners) in hidden do
    let short := owners.length == 1 && !visible.contains label
    for (provider,key) in owners do
      names := names.insert key (if short then label else provider ++ "::" ++ label)
  return names

/-- Prefer the spelling available at the error site. A public alias can
    hide its constituent types. Qualify those names only if ambiguous. -/
def file (files : Source.Files) (message : String) : String := Id.run do
  unless message.contains '#' || message.contains '“' do return message
  let site := files.texts.findSome? fun (path,_) => if message.startsWith (path ++ ":") then some path else none
  let path := site.getD ((files.texts.head?.map Prod.fst).getD "")
  let scope := files.names.getD path {}
  let mut known : Source.Symbols := {}
  for bindings in [scope.nominals,scope.procedures,scope.tables] do
    known := bindings.fold (init := known) fun ids label key =>
      ids.insert key (Source.preferredSpelling label ids[key]?)
  let names := localNominals files.names scope.nominals known
  let location := site.getD ""
  return location ++ render names (message.drop location.length)

end Vive.Compiler.Diagnostic
