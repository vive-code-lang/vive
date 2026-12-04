-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Symbol.Identity

/-! A source type contributes just the descriptors of its own nested
    nominal declarations. Other records can change independently. -/
namespace ViveProofs.Packages.Symbol
open Vive.Core Vive.Compiler.Package

theorem stable {providers : List String} {i : ProcInstance} {a b : List Record}
    (same : Agreement a b (Sources i)) :
    workerSymbol a p i providers = workerSymbol b p i providers :=
  (typed rfl).mpr ⟨rfl,rfl,rfl,same⟩

theorem incoming (p : CheckedProc) (n : String) (t : Ty) (providers : List String) (x y : List Record) :
    workerSymbol x p ⟨n,[t]⟩ providers = workerSymbol y p ⟨n,[t]⟩ providers ↔
      Agreement x y (nominals t) := by
  rw [typed rfl]
  simp [Sources]

end ViveProofs.Packages.Symbol
