-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Source.Syntax

namespace Vive.Source

deriving instance DecidableEq for Line, Formal, Field, Exit, LogicalCall,
  Signature, Procedure, Declaration, Module

end Vive.Source
