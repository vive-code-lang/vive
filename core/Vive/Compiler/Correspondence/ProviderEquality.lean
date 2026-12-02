-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality

namespace Vive.Core

deriving instance DecidableEq for Assembly.Arch, Assembly.Register, Assembly.CpuBit, Assembly.Feature, Assembly.Variant
deriving instance DecidableEq for Effects.Node, Effects.Flow, LinkedWorker, LinkedCall, Effects.Provider
deriving instance DecidableEq for ForeignMode, ExpressionPolicy, CastEvaluation
deriving instance DecidableEq for IEEE.InputKind, IEEE.Comparison, IEEE.Logical, IEEE.Expression
deriving instance DecidableEq for Field, HostOwnedBinding, StorageAllocator, Record
deriving instance DecidableEq for AmbientOp, NativeLeaf

end Vive.Core
