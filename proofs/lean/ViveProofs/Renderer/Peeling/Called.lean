-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Costs
import ViveProofs.Renderer.Peeling.Execution

/-! Start either C interpreter from the private scalar objects of
    the selected entry. Its public result and service state agree
    through both loop variants, with independent block budgets. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {xs ys : List String}

theorem allocated (u : Units xs ys) (found : Worker.resolve ys sym = some w) (sized : Declared w s) :
    Typed (Program.start xs sym s) := by
  have pair := resolver u sym
  rw [found] at pair
  cases h : Worker.resolve xs sym <;> rw [h] at pair <;> cases pair
  rename_i hot p
  rw [Program.start,h]
  change Declared hot s ∧ _
  exact ⟨by unfold Declared at *; rw [←cells p];exact sized,.empty⟩

theorem linked_iff (u : Units xs ys) (found : Worker.resolve ys sym = some w) (sized : Declared w s) :
    Foreign.Execution xs host (Program.start xs sym s) st ok out final ↔
      Foreign.Execution ys host (Program.start ys sym s) st ok out final :=
  runs_iff u (allocated u found sized) (initial u sym s)

theorem called_iff (u : Units xs ys) (found : Worker.resolve ys sym = some w) (sized : Declared w s) :
    (∃ n, Program.invoke xs sym n s = .returned ok out) ↔ ∃ n, Program.invoke ys sym n s = .returned ok out := by
  have pair : Driver.Together (Program.start xs sym s,()) (Program.start ys sym s,()) := ⟨initial u sym s,rfl⟩
  have eq := Driver.returns_iff (flag := ok) (out := out) (t := ()) none u (allocated u found sized) pair
  simpa [Driver.run,Program.invoke] using eq

theorem no_undefined (u : Units xs ys) (found : Worker.resolve ys sym = some w) (sized : Declared w s)
    (ok : ∀ n, Program.invoke ys sym n s ≠ .undefined) : Program.invoke xs sym n s ≠ .undefined := by
  have pair : Driver.Together (Program.start xs sym s,()) (Program.start ys sym s,()) := ⟨initial u sym s,rfl⟩
  exact Driver.defined none u (allocated u found sized) pair ok

end ViveProofs.Renderer.Peeling
