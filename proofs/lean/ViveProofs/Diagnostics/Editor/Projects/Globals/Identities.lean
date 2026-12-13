-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Keys
import ViveProofs.Packages.Loader.Private

/-! A private catalog entry uses the exact identity of a published worker with matching original source name and owning file. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Member)

open ViveProofs.Packages.Loader (Linked linked)

theorem Entry.worker (e : Entry (Vive.Compiler.Package.privateNames xs) doc d p k s) (hidden : d.isPrivate) :
    ∃ m ∈ xs, Linked (d.header.file.getD "",d.sourceName?.getD e.ident) k m :=
  linked (by simpa [key,hidden] using e.identity)

end Projects.Globals

end ViveProofs.Diagnostics.Editor
