-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Methods
import Vive.Core.Reference.Library.WordSet.Methods
import Vive.Core.Reference.Library.PackedKey.Methods
import Vive.Core.Reference.Library.BytePool.Methods

namespace Vive.Core.Reference.Library

/-- Share the lookup instead of specializing every contract on instruction equality. -/
@[nospecialize] def hashMethods [DecidableEq Instr] (graph : Option Checked) (roles : List Slot) :
    Adapter.Raw.Registry := fun name types =>
  WordMap.Methods.get graph roles name types <|> WordSet.Methods.get graph roles name types <|>
  PackedKey.Methods.get graph name types <|> BytePool.Methods.get roles name types

end Vive.Core.Reference.Library
