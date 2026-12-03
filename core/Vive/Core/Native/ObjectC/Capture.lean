-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Siblings
import Vive.C.Objects.Worker

namespace Vive.Core.Native.ObjectC
open C.Objects (Worker Index)
open C.Scalar (Tokens)
open Reference (Value Memory)

/-- The independently parsed block at the actual PC label in the
    named C worker has exactly the tokens of the certified statement. -/
structure Captured (e : Emitter) (definitions : List String) (symbol : String) (pc : Nat) (op : Op) (y n : Nat) where
  emitted : Emission e pc op y n
  tokens : Tokens
  found : C.Objects.blockAt definitions symbol (C.label pc) = some tokens
  same : C.Scalar.Lexer.tokenize emitted.text = some tokens

variable {e : Emitter} {definitions : List String} {symbol : String}
variable {pc : Nat} {op : Op} {y n : Nat}

private theorem uniqueIndex (t : Index definitions) :
    t.get C.Scalar.Worker.name sym = C.Objects.locate definitions sym := by
  unfold C.Objects.locate
  rw [t.first,(C.Objects.prepare definitions).first]

theorem Captured.worker (s : Captured e definitions symbol pc op y n) :
    ∃ text ∈ definitions, ∃ w : Worker, C.Objects.Parser.worker text = some w ∧
      w.name = symbol ∧ w.fetch (C.label pc) = some s.tokens := by
  obtain ⟨w,located,at_⟩ := Option.bind_eq_some.mp s.found
  obtain ⟨row,hit,rfl⟩ := Option.map_eq_some'.mp located
  obtain ⟨member,parsed,named⟩ := (C.Objects.prepare definitions).selected hit
  exact ⟨row.1,member,_,parsed,named,at_⟩

theorem Captured.command (s : Captured e definitions symbol pc op y n) :
    C.Objects.commandAt definitions symbol (C.label pc) s.emitted.certificate.ctx = some s.emitted.certificate.command := by
  have h := s.emitted.certificate.recovered
  simpa [C.Objects.recover,C.Objects.Parser.parse,C.Objects.commandAt,s.same,s.found] using h

/-- Evaluation at a label in the parsed complete worker gives the
    same observation as the emitted statement in isolation. -/
theorem Captured.eval (s : Captured e definitions symbol pc op y n) (m : Memory) (env : C.Objects.Inputs Value) :
    C.Objects.execAt definitions symbol (C.label pc) s.emitted.certificate.ctx env m.regions =
      s.emitted.certificate.run env m := by
  unfold C.Objects.execAt Certificate.run C.Objects.execText
  rw [s.command,s.emitted.certificate.recovered]

theorem Captured.exec (s : Captured e definitions symbol pc op y n)
    (inputs : Operands (ScalarC.homes e) env slots m op) :
    Paired policy (ScalarC.homes e) (C.label y) (C.label n) slots m op
      (C.Objects.execAt definitions symbol (C.label pc) s.emitted.certificate.ctx env m.regions) := by
  rw [s.eval]
  exact s.emitted.exec inputs

def capture (index : Index definitions) (symbol : String) (e : Emitter) (pc : Nat) (op : Op) (y n : Nat) :
    Result (Captured e definitions symbol pc op y n) := do
  let some issued := inspect? e pc op y n | throw "object statement failed typed C validation"
  match defn : index.get C.Scalar.Worker.name symbol with
  | none => throw s!"missing parsed object worker {symbol}"
  | some worker =>
    match at_ : worker.fetch (C.label pc) with
    | none => throw s!"missing object label {C.label pc} in {symbol}"
    | some tokens =>
      if equal : C.Scalar.Lexer.tokenize issued.text = some tokens then
        have found : C.Objects.blockAt definitions symbol (C.label pc) = some tokens := by
          rw [C.Objects.blockAt,←uniqueIndex index,defn]
          exact at_
        return ⟨issued,tokens,found,equal⟩
      else throw s!"worker at {symbol}:{C.label pc} has a different statement"

end Vive.Core.Native.ObjectC
