-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Bindings

/-! The lexical program consists of resolved definitions. Each definition
    uses its own name resolution table. A terminating invocation has a
    finite tree of subinvocations, one for each request made in order.
    A recursive edge may refer back to any definition in the program. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Definition where
  body : Procedure
  resolve : String → Option String

abbrev Definition.target (d : Definition) := Request.localKey d.resolve

abbrev Program := String → Option Definition

namespace Program

inductive Answers (p : Program) : Option String → List UInt64 → Option Packet → Prop where
  | invoke (found : p name = some d) (count : args.length = d.body.arity)
      (run : d.body.yields args log value)
      (replies : ∀ e ∈ log, Answers p (d.target e.request) e.args e.answer) :
      Answers p (some name) args value

def produces (p : Program) (name : String) := p.Answers (some name)

theorem produces_iff (found : p name = some defn) :
    produces p name xs out ↔ xs.length = defn.body.arity ∧
      ∃ log, defn.body.yields xs log out ∧ ∀ e ∈ log, Answers p (defn.target e.request) e.args e.answer := by
  constructor
  · intro h
    cases h with
    | invoke d c r t =>
      cases Option.some.inj (found.symm.trans d)
      exact ⟨c,_,r,t⟩
  · rintro ⟨len,_,h,events⟩
    exact .invoke found len h events

def returns (p : Program) (name : String) (args : List UInt64) (result : Option UInt64) :=
  p.produces name args (Packet.atom result)

end Program

end Vive.Compiler.Correspondence.Lexical
