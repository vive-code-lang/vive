-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Compiler.Correspondence.Equality

namespace Vive.Core

deriving instance DecidableEq for Assembly.Arch, Assembly.Register, Assembly.CpuBit, Assembly.Feature, Assembly.Variant
deriving instance DecidableEq for Effects.Node, Effects.Flow, OwnerRead, ConditionalRead, LinkedWorker, LinkedCall, Effects.Provider
deriving instance DecidableEq for ForeignMode, ExpressionPolicy, CastEvaluation
deriving instance DecidableEq for IEEE.InputKind, IEEE.Comparison, IEEE.Logical, IEEE.Expression
deriving instance DecidableEq for Field, HostOwnedBinding, StorageAllocator, Record
deriving instance DecidableEq for AmbientOp, RegionOp, NativeLeaf

deriving instance DecidableEq for Check.Continuation, Source.Call, Source.Invocation,
  Source.CallMode, Source.SuppliedCall, Source.Instruction, IR.InterfaceMember
deriving instance DecidableEq for IR.GrantSide, IR.GrantCut, ChildWindow,
  FormalBinding, Slot, Line, MapCapture, MapSpec, TableSpec, Proc, MethodBinding, Program

end Vive.Core
