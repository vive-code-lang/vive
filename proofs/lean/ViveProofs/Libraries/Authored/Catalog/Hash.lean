-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.HashMethods

namespace ViveProofs.Libraries.Authored.Catalog
open Vive.Core.Reference.Library

def hash (scope : Option Vive.Core.Checked) := Rule.countedRegistry (hashMethods scope [])

end ViveProofs.Libraries.Authored.Catalog
