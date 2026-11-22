-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.IR

/-- Source identity within a defining module. The method's callable symbol
    may be renamed independently by private linkage or a package import. -/
structure InterfaceMember where
  protocol : String
  name : String
  siblings : List String
  deriving BEq, Repr, Inhabited

end Vive.Core.IR
