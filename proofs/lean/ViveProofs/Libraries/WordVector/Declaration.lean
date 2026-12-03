-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Collection
import Vive.Core.Reference.Library.WordVector.Model

/-! The nominal word-vector module and its opaque finalized owner. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def collection : Collection := ⟨"std.vector","Vector"⟩
def named := collection.named

end ViveProofs.Libraries.WordVector
