-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Methods
import Vive.Compiler.Correspondence.Equality
import ViveProofs.Libraries.Authored.Rule

namespace ViveProofs.Libraries.Authored.Catalog.Deque
open Vive.Core.Reference.Library.WordDeque

def append := Rule.ofCounted Methods.append
def splitOff := Rule.ofCounted Methods.splitOff
def get : Registry := fun name types => (Methods.get name types).map Rule.ofCounted

end ViveProofs.Libraries.Authored.Catalog.Deque
