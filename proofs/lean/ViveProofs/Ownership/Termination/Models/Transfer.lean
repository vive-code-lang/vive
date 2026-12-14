-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Methods
import Vive.Compiler.Correspondence.Equality

/-! Lexical append requests use the same growth policy and ordered
    transfer as the public vector worker for arbitrary residents. -/
namespace ViveProofs.Ownership.Termination.Models.Append
open Vive.Core Reference.Library

abbrev Request := Collection.Dense.Append.Request
abbrev spec := Collection.Dense.Append.spec

def check (g : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec g q) :=
  Collection.Dense.Methods.append.read? g q

end ViveProofs.Ownership.Termination.Models.Append
