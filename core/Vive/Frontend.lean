-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Linked
import Vive.Source.Module.Reader

namespace Vive.Frontend

/-- Elaborate a linked source set with its module identities and import edges. -/
def fromFiles (input : Vive.Source.Files) : Result SourceDeclarations :=
  input.modules >>= declarations

end Vive.Frontend
