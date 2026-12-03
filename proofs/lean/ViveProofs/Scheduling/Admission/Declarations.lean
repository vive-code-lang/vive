-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Files

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence (packageCatalog)
open Vive.Compiler.Package (Unit Admitted)

abbrev Retained (declarations : Declarations) (input : Checked) (root : String) :=
  Catalog (.ok declarations) (.ok input) root root

/-- Check the exact catalog retained by a supplied or packaged
    compilation, using its own logical names and source adapters. -/
def certifyRetained (declarations : Declarations) (input : Checked) (root : String) :
    Result (Retained declarations input root) :=
  translate (.ok declarations) (.ok input) root root >>= catalog

abbrev Package (units : List Vive.Compiler.Package.Unit) (sources : List Admitted) (input : Checked) (root : String) :=
  Retained (packageCatalog sources input units) input root

def certifyPackage (units : List Vive.Compiler.Package.Unit) (sources : List Admitted) (input : Checked) (name : String) :
    Result (Package units sources input name) := certifyRetained (packageCatalog sources input units) input name

theorem package_iff (c : Package units sources input name) (valid : c.memory xs mem) :
    SourceResult (.ok (packageCatalog sources input units)) name policy xs mem v final ↔
      HostResult (.ok input) name policy driver cfg host xs mem v final := c.results valid

end ViveProofs.Scheduling.Admission
