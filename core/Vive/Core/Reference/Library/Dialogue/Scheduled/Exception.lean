-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Scheduled.Probe

/-! A projected method can encounter an invalid response at
    an intermediate call. Its observed prefix witnesses the
    exception even if more instructions have been executed. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

inductive Exception (α : Type) where
  | never
  | possible (reason : List α → Prop) (extends_ : ∀ xs ys, reason xs → reason (xs ++ ys))

namespace Exception
variable {e : Exception α} {P Q : Prop} {xs ys : List α}

def result (e : Exception α) (xs : List α) (P : Prop) : Prop :=
  match e with
  | .never => P
  | .possible why _ => why xs ∨ P

def after (e : Exception α) (xs : List α) : Exception α :=
  match e with
  | .never => .never
  | .possible why extra => .possible (fun ys => why (xs++ys)) (fun ys zs h => by simpa only [List.append_assoc] using extra (xs++ys) zs h)

theorem normal (ran : P) : e.result xs P := by
  cases e
  · exact ran
  · exact .inr ran

theorem then_ (first : e.result xs P) (next : P → (e.after xs).result ys Q) : e.result (xs++ys) Q := by
  cases e with
  | never => exact next first
  | possible why extra => exact first.elim (fun bad => .inl (extra _ _ bad)) next

theorem map (h : e.result xs P) (proof : P → Q) : e.result xs Q := by
  cases e
  · exact proof h
  · exact Or.imp_right proof h

end Exception

end Vive.Core.Reference.Library.Dialogue.Scheduled
