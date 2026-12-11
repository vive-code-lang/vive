-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ByteLayout

/-! Named byte layouts shared by the source reader and declaration interfaces. -/
namespace Vive.Core

structure ByteField where
  name : String
  offset : UInt64
  layout : ByteLayout
  deriving Repr

structure ByteFields where
  name : String
  extent : UInt64
  fields : List ByteField
  deriving Repr

end Vive.Core
