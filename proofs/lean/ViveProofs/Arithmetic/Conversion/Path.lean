-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Effect

/-!
# Interpreting a conversion tree for every argument tuple

The result of the symbolic tree gives both the ordinary return status
and the selected public slot on success. `computes` relates it to
the actual Reference activation and terminal memory, using the
selected procedure's instruction count as sufficient fuel.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)

variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {i : Nat}
open Machine
variable {q : CheckedProc} {pc : Nat}

private theorem resume (model : Model vars tbl slots) (site : q.code[pc]? = some (.step op y n))
    (compute : action? tbl op = some a) :
    Machine.exec p policy (fuel+1) ⟨q, pc, slots⟩ [] m =
      Machine.exec p policy fuel (if pass vars a then ⟨q, y, commit vars slots a⟩ else ⟨q, n, slots⟩) [] m := by
  have ran := model.effect (policy := policy) (m := m) compute
  have advance : Machine.advance p policy ⟨q, pc, slots⟩ [] m =
      .ok (.next (if pass vars a then ⟨q, y, commit vars slots a⟩ else ⟨q, n, slots⟩) [] m) := by
    cases op <;> try contradiction
    all_goals
      cases h : pass vars a <;> simp [Machine.advance, site, ran, effect, h, pure, Except.pure, bind, Except.bind]
  rw [Machine.exec, advance]
  rfl

/-- A successful return publishes the computed value in the chosen
    output slot. A missing computed value is an ordinary refusal. -/
def Publishes (out : Nat) (result : Option Value) (ok : Bool) (slots : Slots) :=
  ok = result.isSome ∧ (ok → slots[out]! = result)

theorem evaluates (path : Path q out n pc tbl tree) (model : Model vars tbl slots) :
    ∃ ok final, Machine.exec p policy (extra+n) ⟨q, pc, slots⟩ [] m = .ok (.returned ok final, m) ∧
      Publishes out (tree.eval vars) ok final := by
  induction path generalizing slots with
  | ok ret term =>
    refine ⟨true, slots, ?_, rfl, ?_⟩
    · simp [Nat.add_succ, Machine.exec, Machine.advance, ret, bind, Except.bind, pure, Except.pure]
    · intro _
      rw [CallInventory.value_eq_join]
      exact model.value _ _ term
  | err ret =>
    refine ⟨false, slots, ?_, rfl, by simp⟩
    simp [Nat.add_succ, Machine.exec, Machine.advance, ret, bind, Except.bind, pure, Except.pure]
  | jump site _ ih =>
    simp only [Nat.add_succ, Machine.exec, Machine.advance, site, pure, Except.pure, bind, Except.bind]
    exact ih model
  | always site calc_ sure _ ih =>
    simp only [Nat.add_succ, resume model site calc_, pass, sure, ↓reduceIte]
    exact ih (model.commit _)
  | cases site calc_ test _ _ iy in_ =>
    simp only [Nat.add_succ, resume model site calc_, pass, test, Tree.eval, decide_eq_true_eq]
    split
    · exact iy (model.commit _)
    · exact in_ model

/-- A formula recovered from the selected procedure specifies its
    return for every argument tuple with the declared physical shapes. -/
theorem computes (code : Computes q out tree) (valid : Inputs p.records q.decl args) :
    ∃ ok final, Machine.exec p policy (extra+q.code.size) (Machine.frame q args) [] m = .ok (.returned ok final, m) ∧
      Publishes out (tree.eval (inputs args)) ok final :=
  evaluates code (enter valid)

end ViveProofs.Arithmetic.Conversion
