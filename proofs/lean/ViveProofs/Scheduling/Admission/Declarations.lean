-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
import ViveProofs.Scheduling.Admission.Files

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence (packageCatalog)
open Vive.Compiler.Package (Unit Admitted)

abbrev Retained (declarations : Declarations) (input : Checked) (root : String) (nominal := false) :=
  Catalog (.ok declarations) (.ok input) root root nominal

/-- Check the exact catalog retained by a supplied or packaged
    compilation, using its own logical names and source adapters. -/
def certifyRetained (declarations : Declarations) (input : Checked) (root : String) (nominal := false) :
    Result (Retained declarations input root nominal) :=
  translate (.ok declarations) (.ok input) root root nominal >>= catalog

abbrev Package (units : List Vive.Compiler.Package.Unit) (sources : List Admitted) (input : Checked) (root : String) (nominal := false) :=
  Retained (packageCatalog sources input units) input root nominal

def certifyPackage (units : List Vive.Compiler.Package.Unit) (sources : List Admitted) (input : Checked) (name : String) (nominal := false) :
    Result (Package units sources input name nominal) := certifyRetained (packageCatalog sources input units) input name nominal

theorem package_iff (c : Package units sources input name nominal) (valid : c.assumptions xs mem) :
    SourceResult (.ok (packageCatalog sources input units)) name policy xs mem v final ↔
      HostResult (.ok input) name policy driver cfg host xs mem v final := c.results valid

end ViveProofs.Scheduling.Admission
