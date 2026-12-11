-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Bank
import Vive.Core.IR.Grants
import Vive.Std.Operations
import Vive.Std.Rules

namespace Vive.Core.IR

def Grants.model (g : Grants) (slots : System.Ctx := []) : Standard.Ctx :=
  ((slots,g.ends),g.publication,g.transaction)

private def GrantSide.model : GrantSide → Frame.Cut Unit
  | .left => .left | .right => .right | .split => .inner ()

def GrantCut.model (c : GrantCut) : Standard.Cut :=
  ((0,c.ends),c.publication.model,c.transaction.model)

def BankOp.model : Bank → System.Op
  | .save bank value => .save bank value
  | .restore dst bank => .restore dst bank
  | .copy dst offset src start count => .copy dst offset src start count
  | .views owner body => .views owner body
  | .cleanup => .cleanup

namespace Bank
export BankOp (model)
end Bank

end Vive.Core.IR

namespace Vive.Std

def ProtocolOp.model : Operation → Standard.Op
  | .channel op => .inl (.channel op)
  | .sendWord wait i => .inl (.sendWord wait i)
  | .recvWord wait i => .inl (.recvWord wait i)
  | .publication op => .inr (.inl op)
  | .transaction op => .inr (.inr op)

namespace Operation
export ProtocolOp (model)
end Operation

end Vive.Std
