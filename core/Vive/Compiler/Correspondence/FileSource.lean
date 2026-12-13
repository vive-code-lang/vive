-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Core.DeferredIndex

namespace Vive.Compiler.Correspondence
open Core

/-- Admission and lexical replay share the original modules and declarations.
    Both are tied to the same captured files. -/
structure FileSource extends Source.Files where
  parsed : Thunk (Result (List Source.Module))
  retained : parsed = Thunk.mk fun _ => toFiles.modules
  declarations : Thunk (Result Frontend.SourceDeclarations)
  linked : declarations = Thunk.mk fun _ => parsed.get.bind Frontend.declarations

instance : Coe FileSource Source.Files := ⟨FileSource.toFiles⟩

def FileSource.of (files : Source.Files) : FileSource :=
  let modules := deferredIndex fun _ => files.modules
  ⟨files,modules,rfl,deferredIndex fun _ => modules.get.bind Frontend.declarations,rfl⟩

theorem FileSource.of_files (src : FileSource) : FileSource.of src.toFiles = src := by
  cases src with | mk files modules retained decls linked => cases retained; cases linked; rfl

def FileSource.check (src : FileSource) (configure : Program → Result Program := pure) : Result Checked := do
  Core.check (← configure (← src.declarations.get).program)

theorem FileSource.check_eq (src : FileSource) (configure : Program → Result Program) :
    src.check configure = Compiler.fromFiles src.toFiles configure := by
  unfold FileSource.check
  rw [src.linked,src.retained]
  change ((src.toFiles.modules >>= Frontend.declarations) >>= _) = (src.toFiles.modules >>= _)
  rw [bind_assoc]
  rfl

end Vive.Compiler.Correspondence
