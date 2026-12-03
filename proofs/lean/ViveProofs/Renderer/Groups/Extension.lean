-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program

/-! Adding declarations after a translation unit preserves every
    defined execution. Each call that was already resolved selects
    the same first matching definition. -/
namespace ViveProofs.Renderer.Groups
open Vive.C.Scalar

private theorem resolve_cons (text : String) (xs : List String) (symbol : String) :
    Worker.resolve (text :: xs) symbol =
      ((Parser.parseWorker text).filter (·.name == symbol) <|> Worker.resolve xs symbol) := by
  unfold Worker.resolve Worker.locate
  rw [Worker.locateWith]
  split
  · rename_i w found
    by_cases named : w.name = symbol <;> cases rest : Worker.locateWith Parser.parseWorker symbol xs <;>
      simp [found,named,rest,Option.filter,beq_eq_false_iff_ne]
  · rename_i bad
    cases rest : Worker.locateWith Parser.parseWorker symbol xs <;> simp [bad,rest]

theorem resolve_append (hit : Worker.resolve xs symbol = some w) : Worker.resolve (xs ++ more) symbol = some w := by
  induction xs with
  | nil => contradiction
  | cons text xs ih =>
    simp only [List.cons_append,resolve_cons] at hit ⊢
    cases h : (Parser.parseWorker text).filter (·.name == symbol) with
    | some => simpa [h] using hit
    | none => simpa [h] using ih (by simpa [h] using hit)

private theorem step_append (valid : Program.step xs w current stack ≠ .undefined) :
    Program.step (xs ++ more) w current stack = Program.step xs w current stack := by
  cases found : w.fetch current.label with
  | none => simp [Program.step,found]
  | some block =>
    cases block with
    | ret => simp [Program.step,found]
    | transfer => simp [Program.step,found]
    | call site =>
      cases named : Worker.resolve xs site.symbol with
      | none => simp [Program.step,Program.enter,found,named] at valid
      | some _ => simp [Program.step,Program.enter,found,named,resolve_append named]

private theorem stuck (n : Nat) : Program.run xs n .undefined = .undefined := by cases n <;> rfl

theorem run_append (valid : Program.run xs fuel start ≠ .undefined) :
    Program.run (xs ++ more) fuel start = Program.run xs fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    cases start with
    | returned | undefined => rfl
    | running w s stack =>
      simp only [Program.run] at valid ⊢
      have good : Program.step xs w s stack ≠ .undefined := by
        intro bad
        rw [bad,stuck] at valid
        exact valid rfl
      rw [step_append good,ih valid]

theorem inUnit_append (valid : Program.inUnit xs w fuel store ≠ .undefined) :
    Program.inUnit (xs ++ more) w fuel store = Program.inUnit xs w fuel store := by
  unfold Program.inUnit at valid ⊢
  have safe : Program.run xs fuel (.running w ⟨w.entry,store⟩ []) ≠ .undefined := by
    intro bad
    rw [bad] at valid
    exact valid rfl
  rw [run_append safe]

end ViveProofs.Renderer.Groups
