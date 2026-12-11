-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Correspondence.Whole

/-! Keep the admitted input, its retained definitions and the selection
    policy together. Service and source reports interpret this same input. -/
namespace Vive.Compiler.Correspondence
open Core

structure Reader where
  packageInput : Bool
  catalog : Catalog
  src : Selection.Inputs
  input : Checked

def report (files : Option Source.Files) (input : Checked) : Reader :=
  let catalog := match files with
    | some f => fileCatalog f input
    | none => Catalog.ofProgram input fun _ => .ok none
  ⟨false,catalog,Selection.standalone input,input⟩

def reportPackage (units : List Package.Unit) (sources : List Package.Admitted) (input : Checked) : Reader :=
  ⟨true,packageCatalog sources input units,Selection.packages units,input⟩

/-- The validation performed for the sourceProgram claim. -/
def Reader.ProgramValidated (r : Reader) (graph : Checked) (named : Selection.Names) (q : CheckedProc) : Prop :=
  (q.decl.params.isEmpty && !q.decl.isMethod && q.decl.nativeLeaf.isNone) ∧
  ∃ v, Selection.validate r.src r.input graph named q.decl.name = .ok v ∧
  ∃ cert, Whole.certify r.catalog v = .ok cert

end Vive.Compiler.Correspondence
