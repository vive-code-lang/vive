-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lake
open Lake DSL System

package viveSourceIO
input_file regularSource where path := "regular.c"

target regularObject (pkg : NPackage _package.name) : FilePath := do
  buildO (pkg.buildDir / "regular.o") (← regularSource.fetch) #["-I", (← getLeanIncludeDir).toString] #["-fPIC"]

lean_lib ViveSourceIO where
  precompileModules := true
  moreLinkObjs := #[regularObject]
