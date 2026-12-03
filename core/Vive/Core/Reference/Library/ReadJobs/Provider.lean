-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ReadJobs.Lifecycle

/-! A provider exposes the outstanding reads through a map from
    handles to jobs. Start reserves a fresh handle. Cancellation leaves
    the reservation live. Join consumes it on either answer and any
    result it reports must belong to that job. These are obligations
    on the adapter performing the actual I/O. -/
namespace Vive.Core.Reference.Library.ReadJobs

open Dialogue

abbrev Outstanding := UInt64 → Option UInt64
abbrev Reports := UInt64 → Read → Prop

def put (live : Outstanding) (h : UInt64) (job : Option UInt64) : Outstanding :=
  fun i => if i = h then job else live i

/-- Projection of one native call onto the outstanding reads. Each
    handle is reusable once its corresponding operation has joined. -/
def Change (reports : Reports) (before : Outstanding) (op : Event) (after : Outstanding) : Prop :=
  match op with
  | .start _ none | .cancel .. => after = before
  | .start job (some key) => before key = none ∧ after = put before key (some job)
  | .join key out =>
    ∃ job, before key = some job ∧ after = put before key none ∧ ∀ r ∈ out, reports job r

def History (reports : Reports) (before : Outstanding) : List Event → Outstanding → Prop
  | [], end_ => end_ = before
  | op :: rest, end_ => ∃ next, Change reports before op next ∧ History reports next rest end_

def Faithful (oracle : Provider.Oracle σ) (live : σ → Outstanding) (reports : Reports) :=
  ∀ sym args m host out after op, oracle (.external sym) args m host out after →
    observe ⟨.external sym,args,out.ok,out.slots⟩ = some op → Change reports (live host) op (live after)

private theorem atCall (ok : Faithful oracle live reports)
    (invoked : Invoked p oracle e host port args (.returned tag slots) m next)
    (observed_ : observe ⟨port,e.slots args,tag,slots⟩ = some op) :
    Change reports (live host) op (live next) := by
  cases port with
  | primitive _ | procedure _ =>
    obtain ⟨_,_,none_⟩ := Option.bind_eq_some.mp observed_
    cases none_
  | external name =>
    obtain ⟨out,ran,eq,_⟩ := invoked
    cases eq
    exact ok _ _ _ _ _ _ _ ran observed_

theorem Faithful.history (ok : Faithful oracle live reports)
    (path : Trace p oracle script e host xs result_ m last) (seen : observed xs = some ops) :
    History reports (live host) ops (live last) := by
  induction path generalizing ops with
  | done => cases seen; rfl
  | branch _ ih => exact ih seen
  | call ran _ _ ih =>
    rw [observed,List.mapM_cons] at seen
    obtain ⟨_,issued,rest⟩ := Option.bind_eq_some.mp seen
    obtain ⟨_,more,done_⟩ := Option.bind_eq_some.mp rest
    cases done_
    exact ⟨_,atCall ok ran issued,ih more⟩

def Correct (reports : Reports) (a b : UInt64) (out : Option (Read × Read)) :=
  ∀ pair ∈ out, reports a pair.1 ∧ reports b pair.2

private theorem supplied (l : ∀ r ∈ x, reports a r) (r : ∀ u ∈ y, reports b u) :
    Correct reports a b (pair x y) := by
  intro p h
  obtain ⟨_,left,rest⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,right,done_⟩ := Option.bind_eq_some.mp rest
  cases done_
  exact ⟨l _ left,r _ right⟩

theorem Jobs.retired (h : Jobs first second xs out) (hist : History reports initial xs final) :
    final = initial ∧ (starts xs).Nodup ∧ Correct reports first second out := by
  cases h with
  | refused =>
    obtain ⟨_,rfl,rfl⟩ := hist
    exact ⟨rfl,by simp [starts],by simp [Correct]⟩
  | @alone key flag result_ =>
    obtain ⟨_,⟨free,rfl⟩,_,rfl,_,rfl,_,⟨_,_,rfl,_⟩,rfl⟩ := hist
    refine ⟨?_,by simp [starts],by simp [Correct]⟩
    funext i
    by_cases eq : i = key <;> simp [put,eq,free]
  | @both a b flag x y =>
    obtain ⟨_,⟨freeA,rfl⟩,_,⟨fresh,rfl⟩,_,rfl,_,⟨j,ha,rfl,left⟩,_,⟨k,hb,rfl,right⟩,rfl⟩ := hist
    have diff : b ≠ a := by rintro rfl; simp [put] at fresh
    have freeB : initial b = none := by simpa [put,diff] using fresh
    have f : first = j := by simpa [put,diff.symm] using ha
    have s : second = k := by simpa [put,diff] using hb
    subst j; subst k
    refine ⟨?_,by simp [starts,diff.symm],supplied left right⟩
    funext i
    by_cases l : i = a
    · simp [put,l,diff.symm,freeA]
    by_cases r : i = b <;> simp [put,l,r,freeB]

theorem Client.handles {client : Client} (cert : client.bound p q) (abi : Provider.Supplies p oracle Published)
    (hostOK : Faithful oracle live reports)
    (run : Provider.Execution p policy (Provider.recording oracle emitted) (Machine.frame q (client.arguments a b)) []
      m (host,[]) stop mem (last,xs)) :
    ∃ events, observed xs = some events ∧ Lifecycle a b client events (visible q.decl.args.length stop) ∧
      History reports (live host) events (live last) := by
  have trace := Client.realized cert abi run
  obtain ⟨events,seen,shape⟩ := lifecycle trace
  exact ⟨events,seen,shape,hostOK.history trace seen⟩

/-- In a complete two-job execution every issued handle is joined
    exactly once. The host's outstanding map is restored, including
    on refusal. Successful results belong to the requested jobs. -/
theorem read_jobs (cert : Client.readJobs.bound p q) (abi : Provider.Supplies p oracle Published)
    (hostOK : Faithful oracle live reports)
    (run : Provider.Execution p policy (Provider.recording oracle emitted) (Machine.frame q (Client.readJobs.arguments a b)) []
      m (host,[]) stop mem (last,xs)) :
    ∃ events out, observed xs = some events ∧ Jobs a b events out ∧
      visible q.decl.args.length stop = result a b out ∧ starts events = joins events ∧ (joins events).Nodup ∧
      live last = live host ∧ Correct reports a b out := by
  have trace := Client.realized cert abi run
  obtain ⟨events,out,decoded,jobs,res⟩ := completed trace
  obtain ⟨eq,once,good⟩ := jobs.retired (hostOK.history trace decoded)
  exact ⟨events,out,decoded,jobs,res,jobs.balance,jobs.balance ▸ once,eq,good⟩

theorem read_jobs_return (cert : Client.readJobs.bound p q) (abi : Provider.Supplies p oracle Published)
    (hostOK : Faithful oracle live reports)
    (run : Provider.Execution p policy oracle (Machine.frame q (Client.readJobs.arguments a b)) []
      m host stop mem last) :
    live last = live host ∧ ∃ out, visible q.decl.args.length stop = result a b out ∧ Correct reports a b out := by
  obtain ⟨_,logged⟩ := run.withLog emitted []
  obtain ⟨_,out,_,_,value,_,_,closed,good⟩ := read_jobs cert abi hostOK logged
  exact ⟨closed,out,value,good⟩

end Vive.Core.Reference.Library.ReadJobs
