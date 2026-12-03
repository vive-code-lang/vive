-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Collection
import Vive.Core.Reference.Library.WordDeque.Model

/-! The nominal word-deque resource and its public domains. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def collection : Collection := ⟨"std.deque","Deque"⟩
def named := collection.named

end ViveProofs.Libraries.WordDeque
