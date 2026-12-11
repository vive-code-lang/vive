-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Core.DeferredIndex

namespace Vive.Compiler.Correspondence
open Core

/-- Admission and lexical replay read the same original modules. Holding
    the parse with its inputs also prevents an edited file from reusing it. -/
structure FileSource extends Source.Files where
  parsed : Thunk (Result (List Source.Module))
  retained : parsed = Thunk.mk fun _ => toFiles.modules

instance : Coe FileSource Source.Files := ⟨FileSource.toFiles⟩

def FileSource.of (files : Source.Files) : FileSource :=
  ⟨files,deferredIndex fun _ => files.modules,rfl⟩

theorem FileSource.of_files (src : FileSource) : FileSource.of src.toFiles = src := by
  cases src with | mk files modules retained => cases retained; rfl

def FileSource.check (src : FileSource) (configure : Program → Result Program := pure) : Result Checked :=
  src.parsed.get.bind fun modules => Compiler.check modules configure

theorem FileSource.check_eq (src : FileSource) (configure : Program → Result Program) :
    src.check configure = Compiler.fromFiles src.toFiles configure := by
  unfold FileSource.check
  rw [src.retained]
  rfl

end Vive.Compiler.Correspondence
