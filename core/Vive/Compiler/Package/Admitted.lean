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
  selectors : Option (List String) × List String := (none,[])

def Admitted.image (a : Admitted) : Unit :=
  {a.product.image with selectorTypes? := a.selectors.1}

end Vive.Compiler.Package
