-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Analysis.Reachable.Fold

/-! Traverse the concrete call graph of a checked program. -/
namespace Vive.Core

abbrev ProcInstance.reachableFromRoots := @Analysis.Reachable.reachableFromRoots ProcInstance _ _ _

def ProcInstance.reachableFrom (root : ProcInstance) (callees : ProcInstance → Result (List ProcInstance)) :=
  ProcInstance.reachableFromRoots [root] callees

abbrev Checked.indexedInstances (p : Checked) (index : Std.HashMap String CheckedProc)
    (methods : MethodReader) (roots : List ProcInstance) :=
  ProcInstance.reachableFromRoots roots (fun i => p.indexedCallees index i methods.select)

/-- Specialization and optimization visit the same concrete call instances.
    Each traversal indexes its own checked revision once. -/
def Checked.instancesFrom (p : Checked) (roots : List ProcInstance) : Result (List ProcInstance) :=
  p.indexedInstances p.proceduresByName (p.methodReader roots.length) roots

def Checked.reachableInstances (p : Checked) (entry : String) : Result (List ProcInstance) :=
  p.instancesFrom [⟨entry,[]⟩]

/-- Reuse the traversal's first-match index for optional and required lookups. -/
structure InstanceReader where
  find? : String → Option CheckedProc
  procedure : String → Result CheckedProc
  instancesFrom : List ProcInstance → Result (List ProcInstance)

abbrev Checked.instanceReader (p : Checked) : InstanceReader :=
  ⟨p.findProc?, p.procedure, p.instancesFrom⟩

@[inline] private def indexedReader (p : Checked) : InstanceReader :=
  let index := p.proceduresByName
  let find := fun name => index[name]?
  { find? := find
    procedure := fun name =>
      match find name with
      | none => .error s!"unknown procedure '{name}'"
      | some q => .ok q
    instancesFrom := fun roots => p.indexedInstances index (p.methodReader roots.length) roots }

@[csimp] private theorem instanceReader_eq : Checked.instanceReader = indexedReader := by
  funext p
  simp only [Checked.instanceReader,indexedReader,Checked.proceduresByName_eq]
  congr 1
  funext name
  unfold Checked.procedure
  cases p.findProc? name <;> rfl

end Vive.Core
