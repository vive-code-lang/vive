-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.WordMap.Methods
import Vive.Core.Reference.Library.WordSet.Methods

namespace ViveProofs.Libraries.Authored.Catalog
open Vive.Core.Reference.Library

def hash : Registry := fun name types =>
  ((WordMap.Methods.get name types) <|> (WordSet.Methods.get name types)).map Rule.ofCounted

end ViveProofs.Libraries.Authored.Catalog
