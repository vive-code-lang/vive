-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProcedureNames
import Vive.Compiler.Package.Names
import Vive.Core.Check.Names
import ViveProofs.Specification.Inventory
import ViveProofs.Specification.FileReader

/-! Check every local concrete body of a captured module. The inventory is
    scoped to its defining file or package. Each entry's certificate covers
    its selected graph, including reachable imports and generic instances. -/
namespace ViveProofs.Specification
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

def moduleRequest (files : Vive.Source.Files) (configure : Program → Result Program := pure) :
    Inventory.Request Checked (FileReader.FileCertificate files configure) where
  admission := fromFiles files configure
  program := id
  owned := fun _ => Coverage.ownedByFile files.texts.head!.1
  read := fun root => certify files root configure

abbrev ModuleCertificate (files : Vive.Source.Files) (configure : Program → Result Program := pure) :=
  Inventory.Certificate (moduleRequest files configure)

private def fileReader (files : Vive.Source.Files) (configure : Program → Result Program) :
    Inventory.Prepare (moduleRequest files configure) := fun input admitted =>
  let reader := FileReader.admitted files configure input admitted
  ⟨reader.get, funext reader.same⟩

/-- Evaluate the inventory with a shared source graph and catalog. -/
def certifyModule (files : Vive.Source.Files) (configure : Program → Result Program := pure) :
    Result (ModuleCertificate files configure) :=
  Inventory.validatePrepared _ (fileReader files configure)

theorem certifyModule_eq : certifyModule files configure = Inventory.validate (moduleRequest files configure) :=
  Inventory.validatePrepared_eq _ (fileReader files configure)

theorem module_iff (h : fromFiles files configure = .ok p) :
    (certifyModule files configure).isOk ↔
      ∀ q, Inventory.Eligible p (Coverage.ownedByFile files.texts.head!.1) q →
        (certify files q.decl.name configure).isOk := by
  rw [certifyModule_eq]
  exact Inventory.all_bodies (req := moduleRequest files configure) h

theorem module_failure (h : fromFiles files configure = .ok p) :
    certifyModule files configure = .error why ↔
      Inventory.FirstError (fun n => certify files n configure) why
        (Inventory.names p (Coverage.ownedByFile files.texts.head!.1)) := by
  rw [certifyModule_eq]
  exact Inventory.first_failure (req := moduleRequest files configure) h

theorem ModuleCertificate.input_eq (c : ModuleCertificate files configure) (root) (member : root ∈ c.roots) :
    (c.get root member).translation.input = c.input :=
  Except.ok.inj ((c.get root member).translation.loaded.symm.trans c.admitted)

theorem ModuleCertificate.callable_names (c : ModuleCertificate files configure) : CallableNames c.input :=
  fromFiles_names c.admitted

/-- Each member name denotes one compiled procedure, including private workers. -/
theorem ModuleCertificate.distinct (c : ModuleCertificate files configure) : c.roots.Nodup :=
  Inventory.names_unique (fromFiles_unique c.admitted)

theorem ModuleCertificate.lookup (c : ModuleCertificate files configure) (mem : q ∈ c.input.procs) :
    c.input.findProc? q.decl.name = some q :=
  findDecl?_named (fromFiles_unique c.admitted) mem

abbrev PackageEntry (units : List Package.Unit) (sources : List Package.Admitted) (root : String) :=
  Verified fun t : Packages.Translation units sources root => Certificate t.selected

/-- `identity` is the requested root package, as passed to the package
    coverage query. Its dependencies participate in linking and selection. -/
def packageRequest (units : List Package.Unit) (sources : List Package.Admitted) (identity : String) :
    Inventory.Request Checked (PackageEntry units sources) where
  admission := Package.link units
  program := id
  owned := fun _ => Coverage.ownedByPackage identity
  read := certifyPackage units sources

abbrev PackageModuleCertificate (units : List Package.Unit) (sources : List Package.Admitted) (identity : String) :=
  Inventory.Certificate (packageRequest units sources identity)

private theorem package_select (loaded : Package.link units = .ok input) :
    Packages.certify units sources n =
      (Surface.select input (Selection.packages units) (packageCatalog sources input units) n).map
        (fun t => ⟨input,loaded,t⟩) := by
  unfold Packages.certify
  split
  · rename_i why failed
    cases failed.symm.trans loaded
  · rename_i p ok
    cases Except.ok.inj (ok.symm.trans loaded)
    cases Surface.select input (Selection.packages units) (packageCatalog sources input units) n <;> rfl

private def packageReader (units : List Package.Unit) (sources : List Package.Admitted) (identity : String) :
    Inventory.Prepare (packageRequest units sources identity) := fun input loaded =>
  let select := Surface.select input (Selection.packages units) (packageCatalog sources input units)
  ⟨fun n => do
    let selected ← select n
    return ⟨⟨input,loaded,selected⟩, ← check selected⟩,
   by
    funext n
    change _ = certifyPackage units sources n
    unfold certifyPackage
    rw [package_select loaded]
    unfold select
    cases Surface.select input (Selection.packages units) (packageCatalog sources input units) n <;> rfl⟩

def certifyPackageModule (units : List Package.Unit) (sources : List Package.Admitted) (identity : String) :
    Result (PackageModuleCertificate units sources identity) :=
  Inventory.validatePrepared _ (packageReader units sources identity)

theorem certifyPackageModule_eq : certifyPackageModule units sources identity =
    Inventory.validate (packageRequest units sources identity) :=
  Inventory.validatePrepared_eq _ (packageReader units sources identity)

theorem packageModule_iff (h : Package.link units = .ok p) :
    (certifyPackageModule units sources identity).isOk ↔
      ∀ q, Inventory.Eligible p (Coverage.ownedByPackage identity) q →
        (certifyPackage units sources q.decl.name).isOk := by
  rw [certifyPackageModule_eq]
  exact Inventory.all_bodies (req := packageRequest units sources identity) h

theorem packageModule_failure (h : Package.link units = .ok p) :
    certifyPackageModule units sources identity = .error why ↔
      Inventory.FirstError (certifyPackage units sources) why
        (Inventory.names p (Coverage.ownedByPackage identity)) := by
  rw [certifyPackageModule_eq]
  exact Inventory.first_failure (req := packageRequest units sources identity) h

theorem PackageModuleCertificate.input_eq (c : PackageModuleCertificate units sources identity) (root)
    (member : root ∈ c.roots) : (c.get root member).translation.input = c.input :=
  Except.ok.inj ((c.get root member).translation.linked.symm.trans c.admitted)

theorem PackageModuleCertificate.input_names (c : PackageModuleCertificate units sources identity) :
    c.input.procs.map (·.decl.name) = Package.procedureNames units :=
  (Package.link_exact c.admitted).1

theorem PackageModuleCertificate.callable_names (c : PackageModuleCertificate units sources identity) :
    CallableNames c.input :=
  ⟨Package.link_unique c.admitted,Package.link_methodNames c.admitted⟩

theorem PackageModuleCertificate.distinct (c : PackageModuleCertificate units sources identity) :
    c.roots.Nodup :=
  Inventory.names_unique (Package.link_unique c.admitted)

theorem PackageModuleCertificate.lookup (c : PackageModuleCertificate units sources identity)
    (mem : q ∈ c.input.procs) : c.input.findProc? q.decl.name = some q :=
  findDecl?_named (Package.link_unique c.admitted) mem

end ViveProofs.Specification
