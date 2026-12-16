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

/-- Reexports project the requirements of the original worker and preserve
    its other facts and checked header. Private workers stay private. -/
theorem published_iff (p : Promises.Published) :
    p ∈ Promises.publish pkg modules members frames slices slots ↔
      ∃ e ∈ exportedNames pkg modules, ∃ m : Member,
        (Std.HashMap.ofList ((sliceMembers slices members ++ members).map fun x => (x.signature.name,x)))[e.symbol]? = some m ∧
        m.signature.isPrivate = false ∧ p.name = e.name ∧ p.shape = (Promises.shapes frames slots)[e.symbol]? ∧
        p.worker = {m with requirements := Promises.sourceRequirements (childFrames slices members) m.requirements} := by
  simp only [Promises.publish,List.mem_filterMap]
  constructor
  · rintro ⟨e,hit,run⟩
    obtain ⟨m,found,more⟩ := Option.bind_eq_some.mp run
    cases h : m.signature.isPrivate <;> simp [h,guard,failure] at more
    cases more
    exact ⟨e,hit,m,found,h,rfl,rfl,rfl⟩
  · rintro ⟨e,hit,m,found,visible,label,shape,worker⟩
    refine ⟨e,hit,?_⟩
    rw [found]
    simp [visible,guard,←label,←shape,←worker]

end ViveProofs.Packages.Contracts
