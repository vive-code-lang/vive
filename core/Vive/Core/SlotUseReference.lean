import Vive.Core.SlotUse
import Vive.Core.RangeFacts
import Vive.Core.Reference.Operations

namespace Vive.Core.SlotUse
open Reference

@[irreducible] private def Framed (s : Slots) (i : Nat) (action : Result Reference.Effect) :=
  ∀ out, action = .ok out → out.slots[i]? = s[i]?

private theorem frame_bind {v : Result α} {f : α → Result Reference.Effect} :
    Framed s i (v >>= f) ↔ ∀ x, v = .ok x → Framed s i (f x) := by
  cases v <;> simp [Framed, bind, Except.bind]

private theorem frame_pure (out : Reference.Effect) : Framed s i (pure out) ↔ out.slots[i]? = s[i]? := by
  simp [Framed, pure, Except.pure]

private theorem frame_throw (msg : String) : Framed s i (throw msg) := by simp [Framed, throw]

private theorem set_away {s : Slots} {d i : Nat} (v : Option Value) (away : d ≠ i) :
    (s.set! d v)[i]? = s[i]? := by simp [Array.set!_eq_setIfInBounds, away]

set_option maxHeartbeats 2400000 in
/-- Even without a write summary, an ordinary primitive cannot replace a scalar
    register outside its explicit operands. Calls use their separate transfer rule. -/
theorem unlisted_frame (unknown : Range.writtenSlots true op = none) (apart : disjoint i op = true)
    (raw : runOp policy s mem op = .ok out) : out.slots[i]? = s[i]? := by
  suffices stable : Framed s i (runOp policy s mem op) by
    unfold Framed at stable
    exact stable out raw
  cases op <;> try contradiction
  case host h =>
    unfold Framed
    intro out ran
    rcases (Reference.host_frame ran).2 with unchanged | ⟨d,v,dest,changed⟩
    · rw [unchanged]
    · have away : d ≠ i := by
        intro same
        subst d
        simp [disjoint, footprint, dest] at apart
      rw [changed]
      exact set_away _ away
  case alloc d size =>
    unfold Framed
    intro out result
    obtain ⟨_, _, h⟩ := Reference.alloc_frame result
    have away : d ≠ i := by intro same; subst d; simp [disjoint, footprint] at apart
    rcases h with ⟨_, same⟩ | ⟨_, _, same⟩
    · rw [same]
    · rw [same]; exact set_away _ away
  case fromWords d items =>
    unfold Framed
    intro out result
    have away : d ≠ i := by intro same; subst d; simp [disjoint, footprint] at apart
    rcases Reference.from_words_frame result with same | ⟨_, same⟩
    · rw [same]
    · rw [same]; exact set_away _ away
  all_goals simp [disjoint, footprint] at apart
  all_goals simp only [runOp, frame_bind, frame_pure, frame_throw]
  all_goals
    iterate 7
      all_goals try intros
      all_goals try simp (disch := omega) only [frame_bind, frame_pure, frame_throw, set_away]
      all_goals try split
  all_goals try simp (disch := omega) only [frame_bind, frame_pure, frame_throw, set_away]

end Vive.Core.SlotUse
