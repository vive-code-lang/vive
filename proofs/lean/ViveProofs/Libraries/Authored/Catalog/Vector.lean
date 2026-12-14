-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Projection
import Vive.Core.Reference.Library.WordVector.Methods

namespace ViveProofs.Libraries.Authored.Catalog.Vector
open Vive.Core.Reference.Library

def append := Rule.ofCounted WordVector.Methods.append

def get : Registry := Rule.countedRegistry WordVector.Methods.get

end ViveProofs.Libraries.Authored.Catalog.Vector
