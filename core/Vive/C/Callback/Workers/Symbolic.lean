-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Simulation

/-! Evaluate an acyclic path of the parsed C graph over word expressions and named view inputs. A concrete instantiation supplies the indicated comparison and external response. The resulting equation for every larger budget follows from the independent interpreter’s frame simulation. -/
namespace Vive.C.Callback.Workers

open Views (Descriptor)

abbrev Symbols := Slots Term Nat

structure Env where
  cells : Nat → UInt64
  views : Nat → Descriptor

def Env.eval (e : Env) : Term → UInt64
  | .word val => val
  | .length i => (e.views i).len
  | .cell i => e.cells i
  | .plus a b => e.eval a + e.eval b
  | .times a b => e.eval a * e.eval b

def Env.map (e : Env) : Map Term Nat UInt64 Descriptor := ⟨e.eval,e.views⟩
def point (v : Descriptor) (xs : List UInt64) : Env := ⟨fun i => xs[i]?.getD 0,fun _ => v⟩

structure Test where
  predicate : Predicate
  lhs : Term
  rhs : Term
  value : Bool
  deriving DecidableEq, Repr

def test (side : Option Test) (p : Predicate) (x y : Term) : Option Bool := do
  let t ← side
  if p = t.predicate ∧ x = t.lhs ∧ y = t.rhs then some t.value else none

def symbolic (guard_ : Option Test) : Algebra Term Nat :=
  ⟨.word,.length,.plus,.times,test guard_⟩

def Valid (e : Env) (side : Option Test) : Prop :=
  ∀ t ∈ side, t.predicate.holds (e.eval t.lhs) (e.eval t.rhs) = t.value

theorem Valid.preserves (v : Valid e side) : Preserves e.map (symbolic side) concrete := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro p x y ok h
  cases side with
  | none => cases h
  | some t =>
    simp [symbolic,test] at h
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := h
    exact congrArg some (v t rfl)

structure Offer where
  signature : List Mode
  message : Leaf Term Nat
  deriving DecidableEq, Repr

def service (offer : Option Offer) : Host Term Nat := fun sym modes_ values => do
  let t ← offer
  if (sym = t.message.symbol ∧ modes_ = t.signature) ∧ values = t.message.slots then some t.message.returned else none

def Supplies (e : Env) (offer : Option Offer) (host : Host UInt64 Descriptor) :=
  ∀ t ∈ offer, host t.message.symbol t.signature (e.map.slots t.message.slots) = some (e.map.result t.message.returned)

theorem Supplies.relates (s : Supplies e offer host) : Relates e.map (service offer) host := by
  constructor
  intro id modes_ args r ran
  cases offer with
  | none => cases ran
  | some t =>
    simp [service] at ran
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ran
    exact s t rfl

structure Path where
  symbol : String
  signature : List Mode
  args : Symbols
  side : Option Test
  offer : Option Offer
  result : Return Term Nat
  deriving DecidableEq, Repr

def Path.answer (c : Path) : Answer Term Nat := ⟨c.result,(c.offer.map Offer.message).toList⟩
def Path.check (c : Path) (p : Program) : Prop :=
  exec p (service c.offer) (symbolic c.side) (budget p) c.symbol c.signature c.args = some c.answer

instance : Decidable (Path.check c p) := by unfold Path.check; infer_instance

theorem Path.exec (c : Path) (h : c.check p) (ok : Valid e c.side)
    (provider : Supplies e c.offer host) (enough : budget p ≤ fuel) :
    Workers.exec p host concrete fuel c.symbol c.signature (e.map.slots c.args) = some (e.map.answer c.answer) :=
  ok.preserves.exec provider.relates h enough

end Vive.C.Callback.Workers
