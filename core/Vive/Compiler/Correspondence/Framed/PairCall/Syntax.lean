-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Syntax
import Vive.Core.ExclusiveSlices.Lines

/-! A paired grant starts from the same spelling as a resident
    callback. Its initial coordinate denotes the cut or first
    endpoint. The additional endpoints precede the state. -/
namespace Vive.Compiler.Correspondence.Framed.PairCall

structure Plan where
  call : EditCall.Plan
  mode : Core.ExclusiveSlices.PairKind

def pair (splitAt : Bool) : Core.ExclusiveSlices.PairKind := if splitAt then .split else .ranges

def form (splitAt : Bool) := if splitAt then "split.call" else "ranges.call"

end Vive.Compiler.Correspondence.Framed.PairCall
