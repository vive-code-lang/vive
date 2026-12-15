-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.C.Views

inductive Kind where
  | word
  | loan
  | aggregate
  | bytes (edit : Bool)
  | flag
  | fixed (rep : Core.IntRep)
  deriving DecidableEq, Repr

def descriptor (edit : Bool) := if edit then "vv_mutbytes" else "vv_bytes"

structure Mode where
  kind : Kind
  pointer : Bool
  deriving Repr, DecidableEq

end Vive.C.Views
