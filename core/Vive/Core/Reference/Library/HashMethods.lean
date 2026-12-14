-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Methods
import Vive.Core.Reference.Library.WordSet.Methods
import Vive.Core.Reference.Library.PackedKey.Methods
import Vive.Core.Reference.Library.BytePool.Methods

namespace Vive.Core.Reference.Library

def hashMethods [DecidableEq Instr] : Adapter.Raw.Registry := fun name types =>
  WordMap.Methods.get name types <|> WordSet.Methods.get name types <|>
  PackedKey.Methods.get name types <|> BytePool.Methods.get name types

end Vive.Core.Reference.Library
