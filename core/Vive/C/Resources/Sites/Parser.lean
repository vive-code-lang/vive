-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Destructors
import Vive.C.WorkerSource

/-! Read the complete C release block. The callee receives a pointer
to the named lvalue and returns to an unconditional successor.
Bare pointers and addresses of dereferences identify the same home. -/
namespace Vive.C.Resources.Sites

open Scalar (Place Tokens Actual)

def object (a : Actual) := if a.pointer then a.place else Place.deref a.place

structure Call where
  symbol : String
  pointer : Actual
  next : String
  deriving Repr,DecidableEq

def Call.place (c : Call) := object c.pointer

def parse (ts : Tokens) : Option Call := do
  let (op,rest) ← Destructors.call ts
  let (next,[]) ← Scalar.Parser.jump rest | none
  return ⟨op.target,op.arg,next⟩

theorem parsed (hit : parse ts = some site) :
    ∃ tail, Destructors.call ts = some (⟨site.symbol,site.pointer⟩,tail) ∧ Scalar.Parser.jump tail = some (site.next,[]) := by
  obtain ⟨⟨op,tail⟩,got,next⟩ := Option.bind_eq_some.mp hit
  obtain ⟨⟨jump,rest⟩,go,match_⟩ := Option.bind_eq_some.mp next
  cases rest <;> try contradiction
  cases Option.some.inj match_
  exact ⟨tail,got,go⟩

end Vive.C.Resources.Sites
