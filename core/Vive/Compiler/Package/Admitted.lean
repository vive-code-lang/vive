-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Product
import Vive.Surface.Package.Prepared

/-! An admitted image and its retained source inputs. -/
namespace Vive.Compiler.Package

structure Admitted where
  product : Product
  modules : List Source.Module
  paths : List String
  sources : Surface.Package.Prepared
  /-- Only a retained source unit needs its exact slice import environment. -/
  sliceImports? : Option (String × List Unit) := none
  localFiles : Bool := false
  missingTemplates : Std.HashSet String := {}

end Vive.Compiler.Package
