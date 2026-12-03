-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Entry
import Vive.Core.Reference.Library.Search.Adapter

/-! S-LIBRARY-044. Checks both the public Surface alternatives (including
    order and number of payload words) and the actual linked instructions. -/
namespace ViveProofs.Libraries.Search
open Vive.Core Reference
open Library.Search

def layout (e : Entry s root) : Query → Prop
  | .bound _ => e.result = .word
  | .find => e.cases = [("Ok",[.word]),("Err",[.word])]
  | .bounds => e.cases = [("Missing",[.word,.word]),("Found",[.word,.word])]
  | .binary => False

instance (e : Entry s root) (q : Query) : Decidable (layout e q) := by
  cases q <;> unfold layout <;> infer_instance

structure Certificate (s : Supplied.Snapshot) (root : String) (q : Query) where
  entry : Entry s root
  parameters : entry.arguments = [.span,.word]
  alternatives : layout entry q
  direct : Direct entry.graph entry.proc q

def certify (s : Supplied.Snapshot) (root : String) (q : Query) : Result (Certificate s root q) := do
  let e ← entry s root
  if check : e.arguments = [.span,.word] ∧ layout e q then
    let some d := Direct.certify? e.graph e.proc q | throw s!"'{root}' does not implement {q.name}"
    return ⟨e,check.1,check.2,d⟩
  else throw s!"'{root}' has a different argument or result declaration from {q.name}"

/-- From any sorted unsigned span and key, the retained source and the
    linked runner terminate with the same tag and exact insertion indexes.
    The half-open range contains exactly the indices whose values equal
    the key. Inputs, provider state and memory are preserved. -/
theorem Certificate.search (c : Certificate s root q) (xs : Words) (fit : fits xs) (sorted : Sorted xs)
    (key : UInt64) (policy : RunPolicy) (m : Memory) :
    ResultAt c.entry policy c.direct.steps (q.args xs key) m true (q.out xs key) m ∧
      Side.lower.Boundary xs key (lower xs key) ∧ Side.upper.Boundary xs key (upper xs key) ∧
      ∀ i : Nat, xs[i]? = some key ↔ lower xs key ≤ i ∧ i < upper xs key := by
  have public_ : q ≠ .binary := by intro h; subst q; exact c.alternatives
  have h := c.entry.resultAt (c.direct.returns xs fit sorted key policy m)
  simp only [Query.exit,if_neg public_] at h
  exact ⟨h,Side.lower.boundary sorted key,Side.upper.boundary sorted key,member_iff sorted key⟩

end ViveProofs.Libraries.Search
