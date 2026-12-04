-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pthreads.Verify
import Vive.C.Service.Body.Scheduling.Threads.Changes
import Vive.C.Service.Body.Scheduling.Threads.Borrowing
import Vive.C.Service.Body.Scheduling.Edges
import Vive.C.Service.Body.Scheduling.Resolution

/-!
# Pthread steps across all C effect interleavings

Compare the actual site response and every live scope before and
after a turn. The search visits both creation outcomes and all
runtime responses. The finite set of scope paths suffices because
all other addresses are vacant on both sides.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

def validates (s : State) (e : Event) (t : State) (p : Path) :=
  (e.use p).valid (atPath s p) (atPath t p)
instance : Decidable (validates s e t p) := by unfold validates; infer_instance

def Known (defs : Definitions) (s : Saved) :=
  Parser.Pthreads.Listed defs s.parent.frame.fn s.parent.frame.next s.site
instance : Decidable (Known defs k) := by unfold Known; infer_instance

def boundTo (defs : Definitions) : Action → Bool
  | .create h => decide (Known defs h.saved)
  | _ => true

def check (defs : Definitions) (s : State) (path : Path) (started : Bool) (t : State) :=
  let e := choose s path started
  boundTo defs e.action && response defs s e t && (e.path :: paths s.1 ++ paths t.1).all fun p => decide (validates s e t p)

def monitor (defs : Definitions) : Goal :=
  ⟨fun _ => true,fun s => alive s && (s.1.stopped || Edges.all .creation (check defs) defs s)⟩

structure Follows (defs : Definitions) (s : State) (e : Event) (t : State) : Prop where
  before : alive s
  selected : ∃ i b, mark s (i,b) = e
  declared : boundTo defs e.action
  response : response defs s e t
  leases : ∀ p, (e.use p).valid (atPath s p) (atPath t p)

theorem intact (ok : (monitor defs).always s) : alive s := (Bool.and_eq_true_iff.mp ok).1

theorem follows (ok : (monitor defs).always s) (live_ : s.1.stopped = false) (ran : (step defs i b s).run cfg = some t) :
    Follows defs s (mark s (i,b)) t := by
  have guards := (Bool.and_eq_true_iff.mp ok).2
  rw [live_] at guards
  let e := mark s (i,b)
  have checked : check defs s (s.1.route i) b t := Edges.sound guards ran
  obtain ⟨ret,paths_⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨decl,ret⟩ := Bool.and_eq_true_iff.mp ret
  refine ⟨intact ok,⟨_,_,rfl⟩,decl,ret,fun p => ?_⟩
  by_cases h : p ∈ e.path :: paths s.1 ++ paths t.1
  · exact of_decide_eq_true (List.all_eq_true.mp paths_ p h)
  · simp only [List.mem_append,List.mem_cons,not_or] at h
    rw [absent h.1.2,absent h.2]
    exact vacant (Ne.symm h.1.1)

end Vive.C.Service.Body.Scheduling.Threads
