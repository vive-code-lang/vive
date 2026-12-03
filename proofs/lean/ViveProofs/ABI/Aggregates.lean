-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Execution
import ViveProofs.ABI.Aggregates.Providers

/-!
# Automatic word records and resources in a generated C worker

The checked type declaration fixes every member's position and type.
Packing consumes the corresponding source cells and initializes the
complete C struct. Unpacking transfers its members to the declared
destinations. The same relation holds when lending a private struct to
a helper through its restricted parameter.
-/
namespace ViveProofs.ABI.Aggregates
open Vive.Core Native Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.Compiler.Rendered (Emitted)
open Mapped.Bodies (Holds Agreement)
variable {source : Checked} {l : Lowering} {name : String}

abbrev Issued (source : Checked) (l : Lowering) (name : String) :=
  (made : Emitted l) × Group (unitInventory source made.unit) (name,l.toModule.symbol name)

def Issued.unit (code : Issued source l name) := code.1.unit
def Issued.proof (code : Issued source l name) := code.2

/-- Check the original graph against the worker and all reachable
bodies in the emitted unit. -/
def inspect (source : Checked) (l : Lowering) (name : String) : Result (Issued source l name) := do
  let made ← Emitted.read l
  return ⟨made,← group (unitInventory source made.unit) (name,l.toModule.symbol name)⟩

def CRun (unit_ : Vive.C.TranslationUnit) (memory : Body.Space) (symbol : String) (initial : Body.Cells) (fuel : Nat) :=
  Body.invoke memory unit_.definitions symbol initial fuel (types := Body.products unit_.declarations)

theorem declared (code : Issued source l name) (selected : (unitInventory source code.unit).lookup k = some ctx)
    (used : v ∈ ctx.worker.vars) (ty : v.ty = .product alias n) :
    ∃ text ∈ code.unit.declarations, ∃ entries, Body.typedefs text = some entries ∧ (alias,n) ∈ entries :=
  product_type (graph := source) (unit_ := code.unit) selected used ty

theorem agreement (code : Issued source l name) (size : args.size = code.proof.root.proc.decl.args.length)
    (entry : Holds ⟨source.records,{}⟩ space m (inputs code.proof.root.proc) cells (entrySlots code.proof.root.proc args)) (fuel : Nat) :
    Agreement code.proof space m (exec source policy fuel (frame code.proof.root.proc args) [] m)
      (CRun code.unit space (l.toModule.symbol name) cells fuel) :=
  Mapped.Bodies.unit_agreement (graph := source) (unit_ := code.unit) code.proof size entry fuel

end ViveProofs.ABI.Aggregates
