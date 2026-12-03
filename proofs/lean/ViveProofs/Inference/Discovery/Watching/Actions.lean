-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Watching.Tracking

/-! Each primitive action preserves live subscriptions. Reading
    an unknown original slot registers the current declaration
    on that representative. Enqueuing follows the event of
    the actual learned equality. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

open PrivateInputs (allocate observe learn Snapshot Pending)

theorem allocation (q : Snapshot old) (bound : Bounded q.forest.nodes) (ty : Option Ty) :
    Tracking q (allocate ty q).2 := by
  change Tracking q {q with forest := q.forest.push ty}
  exact .from_event (.refl _) (fun _ b => pushed bound b ty)

theorem observed (q : Snapshot old) (i : Var) : (observe i q).1 = typeAt q.forest i :=
  (q.forest.find i).trace.types _

theorem observe_live (q : Snapshot old) (i v : Var) : live (observe i q).2.forest v = live q.forest v :=
  compressed (q.forest.find i) v

private theorem observing_queue (q : Snapshot old) (i : Var) :
    (observe i q).2.pending = if typeAt q.forest i = none then q.pending.subscribe (root q.forest i) else q.pending := by
  change (if (observe i q).1.isNone then q.pending.subscribe (root q.forest i) else q.pending) = _
  simp only [observed,Option.isNone_iff_eq_none]

theorem observing (q : Snapshot old) (i : Var) : Tracking q (observe i q).2 := by
  refine .from_event (event := .unchanged) ?_ (fun v _ => observe_live q i v)
  rw [observing_queue]
  split
  · exact subscribed ..
  · exact .refl _

/-- The receiver can be an alias of the original slot. Having the
    same unresolved representative is enough for its subscription. -/
theorem waits {q : Snapshot old} (slots : Rooted n q.forest q.pending.queue) (original : v < n)
    (missing : typeAt q.forest i = none) (alias : live q.forest i = live q.forest v) :
    Waiting (observe i q).2.forest (observe i q).2.pending.queue v q.pending.queue.current := by
  have at_ : live q.forest v = some (root q.forest i) := by rw [←alias,live,if_pos missing]
  obtain ⟨ds,seen⟩ := slots v original _ at_
  obtain ⟨more,found,joined⟩ := listens q.pending seen
  refine ⟨_,more,(observe_live ..).trans at_,?_,joined⟩
  rw [observing_queue,if_pos missing]
  exact found

theorem learning (q : Snapshot old) (bound : Bounded q.forest.nodes) (hi : i < q.forest.nodes.size)
    (hj : j < q.forest.nodes.size) : Tracking q (learn i j q).2 := by
  let result := q.forest.learn i j
  change Tracking q {q with forest := result.1,pending := response q.pending result.2}
  exact .from_event (dispatch q.pending result.2) (fun v _ => learns q.forest bound hi hj v)

end ViveProofs.Inference.Discovery.Watching
