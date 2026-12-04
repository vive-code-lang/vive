-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Trace

/-!
# Parent threads and stack retention

The owner of a live pthread handle is its enclosing thread. Each
ownership edge descends to a strictly deeper scope. A live handle
and its borrowed lifetime IDs survive until its join or process
exit, even if other scopes run in between.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

def Child (s : State) (owner_ key : Path) :=
  ∃ h, live s key = some h ∧ h.parallel ∧ h.saved.owner = some owner_

theorem Child.descends (ok : alive s) (edge : Child s x y) :
    x.length < y.length ∧ (live s x).any Lease.parallel := by
  obtain ⟨h,here,_,parent⟩ := edge
  obtain ⟨_,active,from_,_⟩ := holds ok here
  refine ⟨owner_shorter (from_.symm.trans parent),?_⟩
  simpa [ancestor,parent] using active

inductive Below (s : State) : Path → Path → Prop
  | step (here : Child s x y) : Below s x y
  | chain (here : Child s x y) (further : Below s y z) : Below s x z

theorem Below.descends (ok : alive s) (edge : Below s x y) : x.length < y.length := by
  induction edge with
  | step here => exact (here.descends ok).1
  | chain here _ ih => exact Nat.lt_trans (here.descends ok).1 ih

theorem Recorded.acyclic (run : Recorded defs input cfg pick k es s) (p : Path) : ¬Below s p p :=
  fun loop => Nat.lt_irrefl _ (loop.descends run.live)

def pending (es : List Event) (p : Path) := ∀ e ∈ es, retired (e.use p) = none ∧ e.action.fatal = false

theorem retains (valid : Action.valid op s t) (has : s.map Entry.lease = some h)
    (wait : retired op = none) (ok : op.fatal = false) : t.map Entry.lease = some h := by
  cases s
  · contradiction
  cases op with
  | retire => contradiction
  | halt => contradiction
  | invalid => contradiction
  | create | decline => cases valid.1
  | internal =>
    cases t
    · contradiction
    have key := valid.1
    simpa [←key] using has
  | enter key side =>
    obtain ⟨_,_,rfl,_⟩ := valid
    cases side <;> exact has

theorem Ledger.retains (log : Ledger p s es t) (active : s.map Entry.lease = some h) (wait : pending es p) :
    t.map Entry.lease = some h := by
  induction log with
  | done => exact active
  | @next e _ _ _ _ step _ ih =>
    obtain ⟨before,safe⟩ := wait e (by simp)
    exact ih (Threads.retains step active before (Event.safe safe)) (fun v got => wait v (List.mem_cons_of_mem e got))

theorem History.borrowed (log : History defs s es t) (active : live s p = some h) (wait : pending es p) :
    live t p = some h ∧ ∀ i ∈ h.saved.cells, s.2.life[i]? = t.2.life[i]? := by
  have alive_ : alive s := by cases log <;> first | assumption | apply Follows.before <;> assumption
  have held := (log.path p).retains active wait
  exact ⟨held,fun _ => preserved alive_ log.stays active held⟩

end Vive.C.Service.Body.Scheduling.Threads
