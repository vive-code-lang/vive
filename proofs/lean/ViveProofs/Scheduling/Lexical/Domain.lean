-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Validation

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Borrowed (Actuals)

/-- An input-domain hypothesis is needed precisely when the
    lexical derivation uses the declared types to discharge guards. -/
def Domains (nominal : Bool) (d : Borrowed.Declaration) (args : Actuals) := nominal → d.accepts args

def requires (nominal : Bool) (d : Borrowed.Declaration) (args : Actuals) (ok : Prop) :=
  if nominal then d.accepts args ∧ ok else ok

theorem requirements : requires nominal d args ok ↔ Domains nominal d args ∧ ok := by
  cases nominal <;> simp [requires,Domains]

variable (c : Borrowed.Certificate p g name target denials false nominal layout)

theorem alignment (run : (p.serial policy denials).produces name xs m val s) : Borrowed.aligned c.entry.proc xs := by
  obtain ⟨fn,_,_,_,hit,ok,_⟩ := Borrowed.Program.produces_iff.mp run
  have src : (p.serial policy denials) name = some c.entry.defn := c.entry.body
  cases Option.some.inj (hit.symm.trans src)
  exact c.entry.valid.carriers.aligned.mp (Option.isSome_iff_exists.mpr ⟨_,ok⟩)

private theorem known (ok : Domains nominal d args) : Borrowed.admitted (d.requires nominal) args := by
  cases nominal
  · exact Borrowed.allowed
  · exact Borrowed.Declaration.accepts_iff.mpr (ok rfl)

theorem serial_iff (ok : Domains nominal c.entry.defn.decl xs) :
    (p.serial policy denials).produces name xs m val s ↔ Borrowed.emits g c.entry.proc policy xs m val s layout :=
  (c.entry.serial policy).given_iff (c.closed.serial policy) rfl (known ok)

theorem serial_back (ok : Domains nominal c.entry.defn.decl xs) (align : Borrowed.aligned c.entry.proc xs)
    (run : Provider.Execution g policy oracle (Borrowed.start c.entry.proc xs (resultWidth c.entry.proc)) [] mem host stop final z) :
    ∃ v slots, (p.serial policy denials).produces name xs mem v final ∧ z = host ∧ stop = .returned (layout.flag v) slots ∧
      Borrowed.output c.entry.profile xs v slots := by
  rw [c.entry.valid.abi.width] at run
  exact (c.entry.serial policy).given_backward (c.closed.serial policy) rfl (known ok) align run

end ViveProofs.Scheduling.Lexical
