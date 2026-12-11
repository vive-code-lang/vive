-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.EraseDups
import Vive.C.Service.Body.Parser.Pthreads.Verify
import Vive.C.Service.Body.Scheduling.Threads.Changes
import Vive.C.Service.Body.Scheduling.Threads.Borrowing
import Vive.C.Service.Body.Scheduling.Edges

/-!
# Pthread steps across all C effect interleavings

Compare the actual site response and every live scope before and
after a turn. The search covers both creation outcomes and all
runtime responses. The finite set of scope paths suffices because
all other addresses are vacant on both sides.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

def validates (s : State) (e : Event) (t : State) (p : Path) :=
  (e.use p).valid (atPath s p) (atPath t p)

/-- For a retained scope, compare the two leases without constructing
    their lifetime lists. Creation and retirement still carry full leases. -/
instance : Decidable (validates s e t p) :=
  match op : e.use p,old : s.1.locate p,next : t.1.locate p with
  | .internal,some (.joined a l r),some (.joined b x y) =>
    let h := Saved.ofScope s.1 p a
    let k := Saved.ofScope t.1 p b
    decidable_of_iff ((h = k ∧ h.sameLife s.2.life t.2.life) ∧
      (status l).keeps (status x) ∧ (status r).keeps (status y)) (by
        simp only [validates,op,Action.valid,Retained,atPath,old,next,alike,holding,rent_eq,h,k])
  | _,_,_ => by unfold validates; infer_instance

def Known (defs : Definitions) (s : Saved) :=
  Parser.Pthreads.Listed defs s.parent.frame.fn s.parent.frame.next s.site
instance : Decidable (Known defs k) := by unfold Known; infer_instance

def boundTo (defs : Definitions) : Action → Bool
  | .create h => decide (Known defs h.saved)
  | _ => true

def check (defs : Definitions) (s : State) (path : Path) (started : Bool) (t : State) :=
  let e := choose s path started
  boundTo defs e.action && response defs s e t &&
    (e.path :: paths s.1 ++ paths t.1).eraseDups.all fun p => decide (validates s e t p)

private def lanes (defs : Definitions) : Edges.PathCheck :=
  fun s p b => .fixed (check defs s p b)

def checks (defs : Definitions) : Monitor where
  before := alive
  turn s i b e := s.1.stopped || Edges.onPath (lanes defs) s i b e

def monitor (defs : Definitions) : Goal := (checks defs).goal defs

structure Follows (defs : Definitions) (s : State) (e : Event) (t : State) : Prop where
  before : alive s
  selected : ∃ i b, mark s (i,b) = e
  declared : boundTo defs e.action
  response : response defs s e t
  leases : ∀ p, (e.use p).valid (atPath s p) (atPath t p)

theorem intact (ok : (monitor defs).always s) : alive s := (Bool.and_eq_true_iff.mp ok).1

private theorem fork_read {site : Fork} (hit : head block = .inr (.fork site)) :
    creation? .effect block = some site := by
  cases pre : block.before <;> simp_all [head,creation?]

private theorem invoked {site : Fork} (arg : Option Task) (inv : invoking arg = some t)
    (op : statement arg = some (.inr (.fork site))) : arg.bind Task.creation? = some site := by
  cases arg with
  | none => contradiction
  | some task =>
    cases task <;> try contradiction
    case active worker g =>
      cases g <;> try contradiction
      obtain ⟨block,read,hit⟩ := Option.map_eq_some'.mp op
      simp [Task.creation?,read,fork_read hit]
    case part => exact fork_read (Option.some.inj op)

private theorem choose_start (s : State) :
    choose s path (s.1.representativeStart b) = choose s path b := by
  cases ready : s.1.mayStart
  · have no := Task.no_site (path := path) s.1 ready
    unfold choose
    dsimp only
    split <;> try rfl
    split <;> try rfl
    rename_i t site call op
    rw [invoked _ call op] at no
    contradiction
  · simp [Task.representativeStart,ready]

theorem follows (ok : (monitor defs).always s) (live_ : s.1.stopped = false) (ran : (step defs i b s).run cfg = some t) :
    Follows defs s (mark s (i,b)) t := by
  have guards : Edges.all (lanes defs) defs s := by
    have selected := (Bool.and_eq_true_iff.mp ok).2
    simpa only [checks,Edges.visitEach,Task.checkStarts,live_,Bool.false_or,Edges.onPath,
      Edges.all] using selected
  let e := mark s (i,b)
  have checked : check defs s (s.1.route i) b t := by
    simpa only [lanes,check,Edges.Check.run,choose_start] using Edges.sound guards ran
  obtain ⟨ret,paths_⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨decl,ret⟩ := Bool.and_eq_true_iff.mp ret
  refine ⟨intact ok,⟨_,_,rfl⟩,decl,ret,fun p => ?_⟩
  by_cases h : p ∈ e.path :: paths s.1 ++ paths t.1
  · change validates s e t p
    exact of_decide_eq_true (List.all_eq_true.mp paths_ p ((mem_eraseDups ..).mpr h))
  · simp only [List.mem_append,List.mem_cons,not_or] at h
    rw [absent h.1.2,absent h.2]
    exact vacant (Ne.symm h.1.1)

end Vive.C.Service.Body.Scheduling.Threads
