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

/-- Reexports use the original worker and its checked header. Private
    workers do not become public even if the module map lists their names. -/
theorem published_iff (p : Promises.Published) :
    p ∈ Promises.publish pkg modules members frames slices ↔
      ∃ e ∈ exportedNames pkg modules,
        (Std.HashMap.ofList ((sliceMembers slices members ++ members).map fun m => (m.signature.name,m)))[e.symbol]? = some p.worker ∧
        p.worker.signature.isPrivate = false ∧ p.name = e.name ∧ p.shape = (Promises.shapes frames)[e.symbol]? := by
  simp only [Promises.publish,List.mem_filterMap]
  constructor
  · rintro ⟨e,hit,run⟩
    obtain ⟨m,found,more⟩ := Option.bind_eq_some.mp run
    cases h : m.signature.isPrivate <;> simp [h,guard,failure] at more
    cases more
    exact ⟨e,hit,found,h,rfl,rfl⟩
  · rintro ⟨e,hit,found,visible,label,shape⟩
    refine ⟨e,hit,?_⟩
    rw [found]
    simp [visible,guard,←label,←shape]

end ViveProofs.Packages.Contracts
