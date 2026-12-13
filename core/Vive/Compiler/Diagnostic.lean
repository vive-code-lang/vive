-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files

namespace Vive.Compiler.Diagnostic

/-- Replace complete identifiers in a refusal, using only registered keys. -/
def render (names : Source.Symbols) (message : String) : String := Id.run do
  if names.isEmpty then return message
  let mut out := ""
  let mut word := ""
  for c in message.toList do
    if c.isAlphanum || c == '_' then word := word.push c
    else
      out := (out ++ names.getD word word).push c
      word := ""
  return out ++ names.getD word word

/-- Prefer the spelling available at the error site. A public alias can
    hide its constituent types. Qualify those names only if ambiguous. -/
def file (files : Source.Files) (message : String) : String := Id.run do
  let site := files.texts.findSome? fun (path,_) => if message.startsWith (path ++ ":") then some path else none
  let path := site.getD ((files.texts.head?.map Prod.fst).getD "")
  let visible := (files.names.getD path {}).nominals
  let mut names := visible.fold (init := ({} : Source.Symbols)) fun ids label key =>
    if ids[key]?.any (· < label) then ids else ids.insert key label
  let mut hidden : Std.HashMap String (List (String × String)) := {}
  for (provider,scope) in files.names do
    for (label,key) in scope.own.nominals do
      unless names.contains key do
        hidden := hidden.alter label fun prior => some ((provider,key) :: prior.getD [])
  for (label,owners) in hidden do
    let short := owners.length == 1 && !visible.contains label
    for (provider,key) in owners do
      names := names.insert key (if short then label else provider ++ "::" ++ label)
  let location := site.getD ""
  return location ++ render names (message.drop location.length)

end Vive.Compiler.Diagnostic
