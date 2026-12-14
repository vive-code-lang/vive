-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Equal
import Vive.Core.Reference.Library.ProductKey.Fold

namespace Vive.Core.Reference.Library.ProductKey

def Layout.operations [ContentKey X] (fmt : Layout X) : ContentKey.Operations X where
  fold? p q := Fold.read? fmt p q
  equal? p q := Equal.read? fmt p q

end Vive.Core.Reference.Library.ProductKey
