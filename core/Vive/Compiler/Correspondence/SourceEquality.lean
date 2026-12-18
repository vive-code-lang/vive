-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Source.Syntax

namespace Vive.Source

private instance {α} [DecidableEq α] : DecidableEq (Thunk α) :=
  fun a b => decidable_of_iff (a.get = b.get) ⟨Thunk.ext,congrArg Thunk.get⟩

deriving instance DecidableEq for Line, Formal, Field, LogicalCall,
  Signature,
  WorkerBody, WorkerSite, ScopedPlace, Procedure, TableType, Declaration, Module

end Vive.Source
