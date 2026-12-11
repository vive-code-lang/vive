-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Distinct

namespace ViveProofs.CoreSyntax

theorem allDistinct_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List α) : Vive.allDistinct xs ↔ xs.Nodup :=
  Vive.allDistinct_iff xs

end ViveProofs.CoreSyntax
