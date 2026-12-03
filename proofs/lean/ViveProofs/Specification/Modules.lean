-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProcedureNames
import Vive.Compiler.Package.Names
import Vive.Core.Check.Names
import ViveProofs.Specification.Inventory
import ViveProofs.Specification.FileReader

/-! Check every local concrete body of a captured module. The inventory is
    scoped to its file, to the given package identity, or to the client of a
    supplied library. Each entry's certificate covers the graph selected for
    that entry, including its reachable imports and generic instances. -/
namespace ViveProofs.Specification
open Vive.Core Vive.Compiler

def moduleRequest (files : Vive.Source.Files) (configure : Program → Result Program := pure) :
    Inventory.Request Checked (FileReader.FileCertificate files configure) where
  admission := fromFiles files configure
  program := id
  owned := fun _ => Coverage.ownedByFile files.texts.head!.1
  read := fun root => certify files root configure

abbrev ModuleCertificate (files : Vive.Source.Files) (configure : Program → Result Program := pure) :=
  Inventory.Certificate (moduleRequest files configure)

/-- Evaluate the inventory with a shared source graph and catalog. -/
def certifyModule (files : Vive.Source.Files) (configure : Program → Result Program := pure) :
    Result (ModuleCertificate files configure) :=
  let reader := FileReader.reader files configure
  Inventory.validateAs (moduleRequest files configure) reader.get (funext reader.same)

theorem certifyModule_eq : certifyModule files configure = Inventory.validate (moduleRequest files configure) :=
  Inventory.validateAs_eq _ _ (funext (FileReader.reader files configure).same)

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

def certifyPackageModule (units : List Package.Unit) (sources : List Package.Admitted) (identity : String) :
    Result (PackageModuleCertificate units sources identity) :=
  Inventory.validate (packageRequest units sources identity)

theorem packageModule_iff (h : Package.link units = .ok p) :
    (certifyPackageModule units sources identity).isOk ↔
      ∀ q, Inventory.Eligible p (Coverage.ownedByPackage identity) q →
        (certifyPackage units sources q.decl.name).isOk :=
  Inventory.all_bodies (req := packageRequest units sources identity) h

theorem packageModule_failure (h : Package.link units = .ok p) :
    certifyPackageModule units sources identity = .error why ↔
      Inventory.FirstError (certifyPackage units sources) why
        (Inventory.names p (Coverage.ownedByPackage identity)) :=
  Inventory.first_failure (req := packageRequest units sources identity) h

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

abbrev ClientEntry (snapshot : Supplied.Snapshot) (root : String) :=
  Verified fun t : Supplied.Translation snapshot root => Certificate t.selected

def clientRequest (snapshot : Supplied.Snapshot) : Inventory.Request Coverage.FileInput (ClientEntry snapshot) where
  admission := snapshot.compile
  program := (·.program)
  owned := fun input => Coverage.ownedByFile input.root
  read := certifyClient snapshot

abbrev ClientModuleCertificate (snapshot : Supplied.Snapshot) := Inventory.Certificate (clientRequest snapshot)

def certifyClientModule (snapshot : Supplied.Snapshot) : Result (ClientModuleCertificate snapshot) :=
  Inventory.validate (clientRequest snapshot)

theorem clientModule_iff {s : Supplied.Snapshot} (h : s.compile = .ok input) :
    (certifyClientModule s).isOk ↔
      ∀ q, Inventory.Eligible input.program (Coverage.ownedByFile input.root) q →
        (certifyClient s q.decl.name).isOk :=
  Inventory.all_bodies (req := clientRequest s) h

theorem clientModule_failure {s : Supplied.Snapshot} (h : s.compile = .ok input) :
    certifyClientModule s = .error why ↔
      Inventory.FirstError (certifyClient s) why
        (Inventory.names input.program (Coverage.ownedByFile input.root)) :=
  Inventory.first_failure (req := clientRequest s) h

theorem ClientModuleCertificate.input_eq (c : ClientModuleCertificate s) (root) (member : root ∈ c.roots) :
    (c.get root member).translation.input = c.input :=
  Except.ok.inj ((c.get root member).translation.compiled.symm.trans c.admitted)

theorem ClientModuleCertificate.callable_names (c : ClientModuleCertificate s) : CallableNames c.input.program := by
  have loaded : s.compile = .ok c.input := c.admitted
  obtain ⟨provider,_,loaded⟩ := Result.bind_ok loaded
  obtain ⟨_,_,loaded⟩ := Result.bind_ok loaded
  exact provider.bind_names loaded

theorem ClientModuleCertificate.input_unique (c : ClientModuleCertificate s) :
    (c.input.program.procs.map (·.decl.name)).Nodup :=
  c.callable_names.procedures

theorem ClientModuleCertificate.distinct (c : ClientModuleCertificate s) : c.roots.Nodup :=
  Inventory.names_unique c.input_unique

theorem ClientModuleCertificate.lookup (c : ClientModuleCertificate s) (mem : q ∈ c.input.program.procs) :
    c.input.program.findProc? q.decl.name = some q :=
  findDecl?_named c.input_unique mem

end ViveProofs.Specification
