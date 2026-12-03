-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment

/-! Validate the optimizer's output against its input. An alignment follows
the reachable instruction pairs in both directions, including through
recursive calls and inserted or shortened chains of jumps. -/

namespace Vive.Compiler.Optimization
open Core Reference Correspondence

/-- Evidence of an unchanged sequence of ordinary operations. Both graphs
resolve the entry to a body, and every reached provider has the same contract. -/
structure Exact (p q : Checked) (root : String) where
  local_ : (p.findProc? root).any (·.decl.nativeLeaf.isNone) = true
  forward : Alignment.Certificate p q root
  backward : Alignment.Certificate q p root

def align (p q : Checked) (root : String) : Result (Exact p q root) := do
  if h : (p.findProc? root).any (·.decl.nativeLeaf.isNone) then
    return ⟨h, ← Alignment.certify p q root, ← Alignment.certify q p root⟩
  throw s!"no local body for '{root}'"

/-- The complete return frame, refusal bit, final memory and provider state
are preserved. A fault retains its terminal memory, including unwind effects. -/
theorem Exact.run (cert : Exact p q root)
    (left : p.findProc? root = some a) (right : q.findProc? root = some b) :
    (∃ r, Provider.Execution p policy oracle (Machine.frame a args) [] m s r n t ∧ Link.outcome r = v) ↔
    (∃ r, Provider.Execution q policy oracle (Machine.frame b args) [] m s r n t ∧ Link.outcome r = v) := by
  have source : a.decl.nativeLeaf = none := by simpa only [left, Option.any_some, Option.isNone_iff_eq_none] using cert.local_
  obtain ⟨_, _, before, after, pair⟩ := cert.forward.lookup root cert.forward.rootMem
  cases Option.some.inj (left.symm.trans before)
  cases Option.some.inj (right.symm.trans after)
  have target := pair.header.2.1.symm.trans source
  constructor
  · rintro ⟨r, ran, same⟩
    obtain ⟨other, match_, eq⟩ := cert.forward.run left right source ran
    exact ⟨other, match_, eq.symm.trans same⟩
  · rintro ⟨r, ran, same⟩
    obtain ⟨other, match_, eq⟩ := cert.backward.run right left target ran
    exact ⟨other, match_, eq.symm.trans same⟩

end Vive.Compiler.Optimization
