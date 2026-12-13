-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Permitted.Values

/-!
# Resuming a completed permitted run after a deterministic step

Only an arithmetic scalar instruction can introduce an alternative
quiet NaN. At any other site, the permitted machine step equals
the ordinary interpreter step. A successful ordinary step with a
closed provider determines the following frame and stack of a
completed execution.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Arithmetic.Floating (Completion)
variable {f : Machine.Frame}

abbrev Run (p : Checked) (policy : RunPolicy) (f : Machine.Frame) (stack : List Machine.Continuation)
    (m : Memory) (ok : Bool) (out : Slots) (final : Memory) :=
  Completion p policy Provider.closed f stack m () (.returned ok out) final ()

def alters : Instr → Bool
  | .step (.scalar _ op) .. => op.arithmetic
  | _ => false

theorem ordinary (site : f.proc.code[f.pc]? = some ins) (fixed : alters ins = false)
    (permitted : Machine.Permitted p policy f stack m result) : Machine.advance p policy f stack m = .ok result := by
  cases permitted with
  | ordinary h => exact h
  | scalar fetch choice =>
    cases Option.some.inj (site.symm.trans fetch)
    cases choice with
    | nan math => exact Bool.false_ne_true (fixed.symm.trans math) |>.elim
    | canonical h => simp [Machine.advance, fetch, h, bind, Except.bind, pure, Except.pure]

theorem after (run : Run p policy f stack m ok out final) (site : f.proc.code[f.pc]? = some ins)
    (fixed : alters ins = false) (move : Machine.advance p policy f stack m = .ok (.next g rest m)) :
    Run p policy g rest m ok out final := by
  cases run with
  | next first tail =>
    have ran := ordinary site fixed first
    cases Except.ok.inj (ran.symm.trans move)
    exact tail
  | stop step =>
    have ran := ordinary site fixed step
    cases Except.ok.inj (move.symm.trans ran)
  | foreign h => cases h; contradiction

theorem unchanged {op : Op} (free : ∀ d s, op = .scalar d s → s.arithmetic = false) : alters (.step op y n) = false := by
  unfold alters
  split
  · rename_i d v eq
    cases eq
    exact free _ _ rfl
  · rfl

end ViveProofs.Arithmetic.Conversion.Permitted
