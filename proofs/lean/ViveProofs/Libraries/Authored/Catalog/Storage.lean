-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Storage

namespace ViveProofs.Libraries.Authored.Catalog.Storage
open Vive.Core.Reference.Library

def registry : Registry := Rule.countedRegistry Collection.Methods.Storage.registry

end ViveProofs.Libraries.Authored.Catalog.Storage
