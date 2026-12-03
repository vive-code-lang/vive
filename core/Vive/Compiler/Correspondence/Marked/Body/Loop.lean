-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

/-! A counted loop captures its endpoint, then introduces the immutable
index in each iteration's lexical scope. A break exits that loop and
a continue visits its next index. Failure leaves the entire invocation
with the pending duties of the current iteration. -/
namespace Vive.Compiler.Correspondence.Marked.Body

def proceed (motion : Motion) : Action Unit := changeState fun s => {s with motion}

def loopTransfer : String → Action Unit
  | "break" => proceed .finish
  | "continue" => proceed .nextIteration
  | name => missing s!"unknown loop transfer '{name}'"

def inLoop (body : Action Unit) : Action Unit := do
  let outer := (← current).repeating
  changeState fun s => {s with repeating := true}
  body
  changeState fun s => {s with repeating := outer}

/-- The continuation of an iteration cannot carry a new marked duty
out of its scope. Break selects the enclosing continuation, while either
fallthrough or continue selects the next iteration. -/
def visit (i : Nat) (name : Surface.Token) (body : Action Unit) (next : Unit → Action Unit) : Action Unit := do
  inScope do
    bindName name (.atom (.literal i.toUInt64))
    inLoop body
  let motion := (← current).motion
  proceed .ordinary
  if motion != .finish then next ()

/-- `left` starts at the declared maximum of the endpoint. The body
is called only on the taken edge of the half-open range test. -/
def iterations (left i : Nat) (limit : Atom) (name : Surface.Token) (body : Action Unit) : Action Unit := do
  if ← test ⟨.lt, .literal i.toUInt64, limit⟩ then
    match left with
    | 0 => missing "endpoint exceeds its declared maximum"
    | n+1 => visit i name body fun _ => iterations n (i+1) limit name body

private theorem evaluated (known : Test.value pred env = some b) :
    Evaluates env (.test pred k) calls exit_ ↔ Evaluates env (k b) calls exit_ := by
  constructor
  · intro got
    cases got with
    | test ans rest => cases Option.some.inj (ans.symm.trans known); exact rest
  · exact .test known

/-- The lexical branch at a representable index is exactly the
mathematical half-open test on the captured endpoint. -/
theorem iteration (held : Atom.word? env limit = some value) (fits : i < 2^64) :
    Evaluates env ((iterations (n+1) i limit name body).run s k) calls end_ ↔
      if i < value.toNat then
        Evaluates env ((visit i name body fun _ => iterations n (i+1) limit name body).run s k) calls end_
      else Evaluates env (k () s) calls end_ := by
  have known : Test.value ⟨.lt, .literal i.toUInt64, limit⟩ env = some (decide (i < value.toNat)) := by
    simp only [Test.value, held]
    change some (decide (i.toUInt64 < value)) = _
    simp [UInt64.lt_iff_toNat_lt, Nat.mod_eq_of_lt fits]
  conv => lhs; rw [iterations]
  change Evaluates env (.test _ _) _ _ ↔ _
  rw [evaluated known]
  by_cases yes : i < value.toNat <;> simp [yes] <;> rfl

def endpointBound (c : Expression.Source) (site : Surface.Site) : Action Nat := do
  let some info := c.fn.exprs[site.key]? | missing "missing loop endpoint type"
  let d ← readResult (domain c.types info.type)
  if d.signed then missing "requires a nonnegative count endpoint"
  return d.upper.toNat

def counted (c : Expression.Source) (name : Surface.Token) (site : Surface.Site) (limit : Datum)
    (body : Action Unit) : Action Unit := do
  iterations (← endpointBound c site) 0 (← word limit) name body

end Vive.Compiler.Correspondence.Marked.Body
