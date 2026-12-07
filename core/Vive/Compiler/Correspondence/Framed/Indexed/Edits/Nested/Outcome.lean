-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Choice

/-! The selected result includes every applied machine-word size
    guard. For representable guarded lengths it agrees with
    direct path selection, on either exit. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference
open Workers (Input Resulting)

def Plan.ordinals (a : Plan) (x : Input) := Workers.ords x.numbers a.path
def Plan.admits (a : Plan) (x : Input) := Workers.admitted x.numbers x.storage a.path
def Plan.representable (a : Plan) (x : Input) := Workers.Representable x.numbers x.storage a.path
def Outcome (a : Plan) (x : Input) (ok : Bool) (next old : Reference.Value) :=
  Workers.Guarded x.numbers x.storage x.item a.path ok next old

theorem Chosen.result {t : Trial} {y : t.Given} (h : Chosen t a x y) :
    Outcome a x t.ok (t.next.value x.env) (t.old.value x.env) := by
  have spec := (Workers.Case.described y).result
  rw [h.input,h.path] at spec
  exact spec

variable {a : Plan} {x : Input} {next old : Reference.Value}

theorem Outcome.accepted (s : Outcome a x ok next old) : ok = a.admits x := s.1

theorem Outcome.changed (s : Outcome a x true next old) :
    replace x.storage x.item (a.ordinals x) = some (next,old) := s.2

theorem Outcome.refused (s : Outcome a x false next old) : next = x.storage ∧ old = x.item := s.2

theorem Outcome.others (s : Outcome a x ok next old) (other : Disjoint j (a.ordinals x)) :
    select next j = select x.storage j := by
  cases ok
  · rw [s.refused.1]
  · exact siblings s.changed other

theorem Outcome.exact (s : Outcome a x ok next old) (fit : a.representable x) :
    Resulting x.storage x.item (a.ordinals x) ok next old := Workers.Guarded.exact s fit

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
