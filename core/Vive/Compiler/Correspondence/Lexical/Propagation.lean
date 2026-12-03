-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Alternatives
import Vive.Compiler.Correspondence.Lexical.Computation

/-! Postfix propagation consumes a copyable Result. Success supplies
    its payload to the enclosing expression. Failure ends the current
    activation with the same error and the destination's padding. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Propagation where
  source : Shape
  target : Shape
  error : Shape
  deriving Inhabited

namespace Propagation

def input (p : Propagation) := Shape.choice [p.source,p.error]
def output (p : Propagation) := Shape.choice [p.target,p.error]
def incoming (p : Propagation) := Shape.capacity [p.source,p.error]
def outgoing (p : Propagation) := Shape.capacity [p.target,p.error]

def repack (p : Propagation) (tag zero : α) (fields : Packet α) :=
  Packet.pack p.outgoing tag zero (fields.take p.error.width)

def apply (p : Propagation) : Packet → Computation (Option Packet)
  | [] => .done none
  | tag::xs =>
    if tag = 0 then .done (some (xs.take p.source.width))
    else if tag = 1 then .early (p.repack 1 0 xs)
    else .done none

theorem success (p : Propagation) (ok : p.source.contains xs) :
    p.apply (Packet.pack p.incoming 0 0 xs) = .done (some xs) := by
  simp [apply,Packet.pack,←Shape.size ok]

theorem failure (p : Propagation) (ok : p.error.contains xs) :
    p.apply (Packet.pack p.incoming 1 0 xs) = .early (Packet.pack p.outgoing 1 0 xs) ∧
      p.output.contains (Packet.pack p.outgoing 1 0 xs) := by
  refine ⟨by simp [apply,repack,Packet.pack,←Shape.size ok],?_⟩
  exact Shape.choice_iff.mpr ⟨1,p.error,xs,rfl,ok,rfl⟩

theorem cases_of_input {p : Propagation} (h : p.input.contains ws) :
    (∃ xs, p.source.contains xs ∧ ws = Packet.pack p.incoming 0 0 xs ∧ p.apply ws = .done (some xs)) ∨
    ∃ xs, p.error.contains xs ∧ ws = Packet.pack p.incoming 1 0 xs ∧
      p.apply ws = .early (Packet.pack p.outgoing 1 0 xs) ∧ p.output.contains (Packet.pack p.outgoing 1 0 xs) := by
  obtain ⟨tag,s,xs,hit,ok,rfl⟩ := Shape.choice_iff.mp h
  have small := (List.getElem?_eq_some_iff.mp hit).1
  have which : tag = 0 ∨ tag = 1 := by
    simp only [←UInt64.toNat_inj,UInt64.reduceToNat,List.length_cons,List.length_nil] at *
    omega
  rcases which with rfl|rfl
  · cases hit; exact .inl ⟨_,ok,rfl,p.success ok⟩
  · cases hit; exact .inr ⟨_,ok,rfl,p.failure ok⟩

def read (env : Surface.TypeEnv) (arg result : Surface.Ty) : Except String Propagation := do
  let .result ok err := arg | throw "propagation requires a Result"
  let .result tgt err' := result | throw "propagation requires a Result destination"
  if err != err' then throw "propagation changes its error type"
  return ⟨← Shape.read env ok,← Shape.read env tgt,← Shape.read env err⟩

end Propagation

end Vive.Compiler.Correspondence.Lexical
