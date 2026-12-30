-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Fields
import ViveProofs.Signatures.Exports

namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Vive.Surface.Package (exportedNames)

abbrev Keys := Option (List String)

def want (keys : Keys) (n : String) := (keys.map Std.HashSet.ofList).all (·.contains n)

def Selected (keys : Keys) (n : String) := ∀ names, keys = some names → n ∈ names

theorem selected : want keys n ↔ Selected keys n := by cases keys <;> simp [want,Selected]

/-- Every label carries the defining worker's projection and checked header. -/
def WorkerAt (members : List Member) (frames : List Vive.Source.Declaration) (slices : List SliceInterface)
    (slots : Promises.SlotTypes) (methods : MethodTable) (p : Promises.Published) (label key : String) :=
  let exposed := sliceMembers slices members ++ members
  let workers := Vive.Analysis.toMap exposed fun m => (m.signature.name,m)
  let groups := Promises.bindingGroups exposed methods
  ∃ m : Member,
    workers[key]? = some m ∧ m.signature.isPrivate = false ∧ p.name = label ∧
    p.shape = (Promises.shapes frames slots)[key]? ∧
    p.worker = {m with requirements := Promises.sourceRequirements workers (childFrames slices members) groups m.requirements}

theorem receiver_iff (p : Promises.Published) :
    (Promises.publish pkg modules members frames slices slots methods).2 label key = some p ↔
      WorkerAt members frames slices slots methods p label key := by
  simp only [Promises.publish,WorkerAt]
  constructor
  · intro run
    obtain ⟨m,found,more⟩ := Option.bind_eq_some.mp run
    cases h : m.signature.isPrivate <;> simp [h,guard,failure] at more
    cases more
    exact ⟨m,found,h,rfl,rfl,rfl⟩
  · rintro ⟨m,found,visible,name,shape,worker⟩
    rw [found]
    simp [visible,guard,←name,←shape,←worker]

theorem published_iff (p : Promises.Published) :
    p ∈ (Promises.publish pkg modules members frames slices slots methods).1 ↔
      ∃ e ∈ exportedNames pkg modules, WorkerAt members frames slices slots methods p e.name e.symbol := by
  change p ∈ (exportedNames pkg modules).filterMap
    (fun e => (Promises.publish pkg modules members frames slices slots methods).2 e.name e.symbol) ↔ _
  simp only [List.mem_filterMap,receiver_iff]

end ViveProofs.Packages.Contracts
