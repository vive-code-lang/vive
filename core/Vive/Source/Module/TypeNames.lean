-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files

namespace Vive.Source

/-- Display names for constituents that have no spelling in the entry scope.
    A manifest unit keeps its module identity. For standalone files, visit
    each import once by its shortest qualifier chain, breaking ties lexically.
    Relative file paths and repeated file stems never identify these types. -/
def Files.hiddenTypeNames (files : Files) (origin : String) : Symbols := Id.run do
  let scopes := files.importPlan.scopes
  let mut paths := ({} : Symbols).insert origin ""
  let mut queue := #[origin]
  for i in [:scopes.size] do
    let some file := queue[i]? | break
    let qualifiers := (scopes.getD file {}).qualifiers
    for (alias,dep) in qualifiers.toArray.qsort (fun a b => a.1 < b.1) do
      if paths.contains dep then continue
      paths := paths.insert dep (paths[file]! ++ alias ++ ".")
      if scopes.contains dep then queue := queue.push dep
  let mut names : Symbols := {}
  for (file,scope) in files.names do
    let some stem := (files.owners[file]?.map (· ++ ".")) <|> paths[file]? | continue
    for (name,id) in scope.own.nominals do
      names := names.insert id (stem ++ name)
  return names

end Vive.Source
