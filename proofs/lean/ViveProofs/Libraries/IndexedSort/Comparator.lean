-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Window
import ViveProofs.Libraries.IndexedSort.Execution
import ViveProofs.Libraries.IndexedSort.Model.Rank

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

/-- Compare two decoded references, returning an order code and
    preserving both references and memory. -/
def Comparator (p : Checked) (pol : RunPolicy) (q : CheckedProc) (sh : ObjectShape) (ord : Order Value) :=
  ∀ x y, Window.Loaded sh x → Window.Loaded sh y → ∀ m, ∃ fuel r,
    Returns p pol fuel (Machine.frame q (pair x y 1)) m true (pair x y r) m ∧ Three ord x y r

namespace Keys

/-- Exact key order of a generated reference comparator. -/
def Means (p : Checked) (q : CheckedProc) (sh : ObjectShape) (ord : Order Value) :=
  ∀ policy m x y, Window.Loaded sh x → Window.Loaded sh y → ∃ fuel r,
    Returns p policy fuel (Machine.frame q (pair x y 1)) m true (pair x y r) m ∧ Rank ord x y r

theorem Means.comparator (h : Means p q sh ord) (pol) : Comparator p pol q sh ord := by
  intro x y a b m
  obtain ⟨fuel,r,run_,rank⟩ := h pol m x y a b
  exact ⟨fuel,r,run_,rank.three⟩

end Keys

end ViveProofs.Libraries.IndexedSort
