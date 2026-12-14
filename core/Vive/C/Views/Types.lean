-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.C.Views

inductive Kind where
  | word
  | loan
  | bytes (edit : Bool)
  | flag
  deriving DecidableEq, Repr

def descriptor (edit : Bool) := if edit then "vv_mutbytes" else "vv_bytes"

structure Mode where
  kind : Kind
  pointer : Bool
  deriving Repr, DecidableEq

end Vive.C.Views
