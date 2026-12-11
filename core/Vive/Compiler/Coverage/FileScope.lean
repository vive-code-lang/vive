-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Entries
import Vive.Source.Module.Files

namespace Vive.Compiler.Coverage
open Core

private def exported (files? : Option Source.Files) (origin? : Option String) : String → Bool :=
  match files?, origin? with
  | some files, some root => (files.exportedFiles [root]).contains
  | _, _ => fun path => origin?.all (· == path)

def fileExports (files? : Option Source.Files) (origin? : Option String) : CheckedProc → Bool :=
  let visible := exported files? origin?
  fun q => !q.decl.isPrivate && visible q.decl.origin

def ownedByFile (path : String) (q : CheckedProc) : Bool :=
  q.decl.origin == path

/-- A named query can inspect the root file's private helpers as well
    as its public re-exports. It cannot inspect other imported bodies. -/
def fileMember (p : Checked) (files? : Option Source.Files) (root name : String) : Result String := do
  if let some q := p.findProc? name then
    unless ownedByFile root q || fileExports files? (some root) q do
      throw s!"procedure '{name}' is outside the public interface of '{root}'"
    return name
  Entries.inFile p root name (files?.bind (·.surfaceModules[root]?)) (fileExports files? (some root))

end Vive.Compiler.Coverage
