-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Execution
import ViveProofs.Optimization.BitDemand.Operands

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

open Physical
open ViveProofs.Optimization.BitDemand (Both KnownAt Sufficient operands_sound)

private theorem bits (h : Matches f x) : KnownAt f x :=
  ⟨h.lower,h.upper,h.bits.clear _,h.bits.set _⟩

/-- The inferred input masks preserve the requested result bits
when two visits agree on those masks. Both inputs come from the
reached operands of the same SSA operation. -/
theorem observed (original : AtFrame c pc s) (alternate : AtFrame c pc t) (acc : Accurate c cache)
    (site : (here c pc).instruction = .step (.bin f dst u v) i j)
    (left : ReadsAt (here c pc) s u a) (right : ReadsAt (here c pc) s v b)
    (left' : ReadsAt (here c pc) t u x) (right' : ReadsAt (here c pc) t v y) :
    Sufficient f mask a b x y (Vive.Core.BitDemand.operands (wordFacts c) f u v mask cache).1 := by
  have hr := (wordFacts_sound c v _ acc).1
  have both {w k z state} (pos : w ∈ Memo.operands (.bin f dst u v))
      (l : ReadsAt (here c pc) s w k) (r : ReadsAt (here c pc) t w z) (h : Accurate c state) :
      Both (wordFacts c w state).1 k z :=
    ⟨bits (original.word site pos l h).1,bits (alternate.word site pos r h).1⟩
  exact operands_sound (wordFacts c) cache f u v (both (.head _) right right' acc) (both (.tail _ (.head _)) left left' hr)

end ViveProofs.Optimization.WordFacts.Feedback
