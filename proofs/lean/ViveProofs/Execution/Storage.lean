-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Serial
import ViveProofs.Execution

/-! The caller's resource contract depends on the storage used by the
    entry. A pool created and recovered inside the entry can hold assets
    between two operations. Its closed boundaries give the same public
    ownership ledger as a frame without destinations. -/
namespace ViveProofs.Execution

open Vive.Core Reference
open FrameOccupancy.Composition (Inputs Outputs)
open Ownership (Asset)
open Ownership.Arena
open Vive.Compiler.ProofReport (EntryChecks)
open Vive.Compiler.Correspondence.Link (outcome)

/-- Read the evidence for the execution path chosen by Scheduler.callable. -/
private def dispatch (c : EntryChecks graph root) : Result (PLift (Execution.Covers c)) := do
  if scheduled : graph.procs.any Capabilities.usesSchedule then
    match tree : c.tree with
    | some (.ok w) => return ⟨by rw [Execution.Covers, if_pos scheduled]; exact ⟨w, tree⟩⟩
    | some (.error e) => throw (reprStr e)
    | none => throw s!"{root}: no scheduled execution certificate"
  else
    match frame : c.frame with
    | .ok cert => return ⟨by rw [Execution.Covers, if_neg scheduled]; exact .inl ⟨cert, frame⟩⟩
    | .error reason =>
      match hosted : c.hosted with
      | some (.ok cert) => return ⟨by rw [Execution.Covers, if_neg scheduled]; exact .inr ⟨cert, hosted⟩⟩
      | some (.error e) => throw (reprStr e)
      | none => throw (reprStr reason)

private theorem dispatch_ok (c : EntryChecks graph root) (covered : Execution.Covers c) :
    (dispatch c).isOk := by
  unfold Execution.Covers at covered
  unfold dispatch
  split
  · rename_i scheduled
    rw [if_pos scheduled] at covered
    obtain ⟨w, hw⟩ := covered
    split <;> first | rfl | simp_all
  · rename_i scheduled
    rw [if_neg scheduled] at covered
    split
    · rfl
    · split <;> first | rfl | simp_all

private theorem composition (c : EntryChecks graph root) (covered : Execution.Covers c) :
    Nonempty (FrameOccupancy.Composition.Certificate (Vive.Compiler.Inspect.declarations graph) graph root true) := by
  unfold Execution.Covers at covered
  split at covered
  · obtain ⟨w, _⟩ := covered
    cases w with
    | ordinary c => exact ⟨c.frame⟩
    | unwind c => exact ⟨c.frame⟩
  · rcases covered with ⟨c, _⟩ | ⟨c, _⟩
    · exact ⟨Interleaving.Hosted.allowProviders c⟩
    · exact ⟨c⟩

/-- Where owned values can reside during a call. -/
inductive Storage where
  | frame
  | scopedPool
  deriving Repr, DecidableEq

namespace Storage

/-- A coverage witness applies to the actual selected runner. The scoped
    pool reader certifies both the serial and the scheduled machine. -/
def Covered (s : Storage) (c : EntryChecks graph root) : Prop :=
  match s with
  | .frame => Covers c
  | .scopedPool => ∃ a, c.arena = some (.ok a) ∧ a.linear.isOk

private def selectScoped (c : EntryChecks graph root) (reason : String) :
    Result {s : Storage // s.Covered c} :=
  match h : c.arena with
  | none => .error reason
  | some (.error e) => .error e
  | some (.ok a) =>
    match cert : a.linear with
    | .error e => .error e
    | .ok _ => .ok ⟨.scopedPool,a,h,by rw [cert]; rfl⟩

/-- Use the ordinary frame contract whenever available. Otherwise ask
    which pool discipline is established by the destination checker. -/
def select (c : EntryChecks graph root) : Result {s : Storage // s.Covered c} :=
  match dispatch c with
  | .ok plain => .ok ⟨.frame,plain.down⟩
  | .error why => selectScoped c why

theorem select_frame (old : Covers c) :
    select c = .ok ⟨.frame,old⟩ := by
  have ok := dispatch_ok c old
  unfold select
  cases eq : dispatch c with
  | ok v => rfl
  | error e => rw [eq] at ok; contradiction

theorem select_iff (c : EntryChecks graph root) : (select c).isOk ↔ ∃ s : Storage, s.Covered c := by
  constructor
  · intro ok
    cases eq : select c with
    | ok s => exact ⟨s,s.property⟩
    | error e => rw [eq] at ok; contradiction
  · rintro ⟨s,h⟩
    cases s with
    | frame => rw [select_frame h]; rfl
    | scopedPool =>
      obtain ⟨a,found,ok⟩ := h
      unfold select
      split <;> try rfl
      unfold selectScoped
      split <;> try {simp_all}
      split <;> first | rfl | simp_all
      cases found
      simp_all [Except.isOk, Except.toBool]

/-- Input capacity must cover the caller's assets. The scoped pool proof
    starts at the boundary of a call that opens its own pool. -/
def Initial (s : Storage) (args : Slots) (m : Memory) : Prop :=
  match s with
  | .frame => Asset.capacity.frame args ≤ m.held
  | .scopedPool => Asset.capacity.frame args ≤ m.held ∧ Linear.Closed m

/-- A provider must supply typed results and balance assets with its
    caller. Its accesses do not mutate an active destination store. -/
def Accounted (s : Storage) (graph : Checked) (oracle : Provider.Oracle σ) : Prop :=
  match s with
  | .frame => Ownership.Accounted graph oracle
  | .scopedPool => Ownership.Arena.Accounted graph oracle

theorem Accounted.closed (s : Storage) (graph : Checked) : s.Accounted graph (@Provider.closed σ) := by
  cases s with
  | frame => exact Ownership.Accounted.closed
  | scopedPool => exact ⟨Ownership.Accounted.closed,fun _ _ _ _ _ _ reply => reply.elim⟩

/-- A scoped pool has been recovered by either ordinary return. -/
def Post (s : Storage) (records : List Record) (d : Proc) (args : Slots) (m : Memory)
    (out : Option (Bool × Slots)) (n : Memory) : Prop :=
  match s with
  | .frame => Exit records d args m out n
  | .scopedPool => Exit records d args m out n ∧ out.isSome ∧ Linear.Closed n

/-- On both ordinary return edges the public parameter slots have their
    declared shapes and preserve the origins of nested loans. -/
theorem Post.outputs {s : Storage} (post : s.Post records d args m (some (ok,slots)) n) :
    Outputs records d args ok slots := by
  cases s with
  | frame => exact Exit.outputs post ok slots rfl
  | scopedPool => exact post.1.outputs ok slots rfl

private theorem scopedExit {p : Checked} {m n : Memory} {out : Machine.Stop}
    (logs : Ownership.Appends m n)
    (h : Linear.Closed n ∧ ∃ ok slots, out = .returned ok slots ∧ Outputs p.records d args ok slots ∧
      Ownership.Balance (fun a => a.frame args) m (fun a => a.frame slots) n) :
    Post .scopedPool p.records d args m (outcome out) n := by
  obtain ⟨recovered,ok,slots,rfl,returns,balances⟩ := h
  refine ⟨⟨?_,?_⟩,rfl,recovered⟩
  · intro _ _ eq
    cases eq
    exact returns
  · rw [outcome,funext (publicAssets_return returns)]
    exact ledger balances logs

theorem Covered.run {c : EntryChecks graph name} {s : Storage} (claim : s.Covered c)
    (resolved : graph.findProc? name = some proc) (inputs : Inputs graph.records proc.decl args)
    (world : s.Initial args m) (providers : s.Accounted graph oracle) (durable : Ownership.Durable oracle)
    (ran : Provider.Execution graph policy oracle (Machine.frame proc args) [] m host out n final) :
    s.Post graph.records proc.decl args m (outcome out) n := by
  cases s with
  | frame =>
    obtain ⟨cert⟩ := composition c claim
    exact provider cert resolved inputs world providers durable ran
  | scopedPool =>
    obtain ⟨a,_,ok⟩ := claim
    cases eq : a.linear with
    | error e => rw [eq] at ok; contradiction
    | ok law =>
      cases Option.some.inj (a.arena.resolved.symm.trans resolved)
      exact scopedExit (Ownership.records durable ran) (law.provider inputs world.2 world.1 providers ran)

open Reference.Interleaving in
private theorem scopedSchedule {c : Ownership.Arena.Certificate src p entry} (law : Linear.Certificate c)
    (inputs : Inputs p.records c.root.decl args) (world : Initial .scopedPool args m)
    (ran : Scheduler.execute p c.root args (Vive.Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) : Post .scopedPool p.records c.root.decl args m (outcome out.stop) out.memory := by
  apply scopedExit _ (law.execute inputs world.2 world.1 ran)
  obtain ⟨ticks,banks,w,run,same⟩ := Schedule.executed ran
  have replies : Hosted.Respondent p c.names Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have transfers : Hosted.Accounted Hosted.closed p (fun _ _ => 0) :=
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ h => by cases h.reply⟩
  rw [← same]
  have schedule := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) run
  let g := Vive.Runtime.Service.Grants.ofEntry c.root.decl.capabilities.entry.model
  let boot := Scheduler.privateBanks {protocols := g.shared,memory := m}
    (Vive.System.initial args.size).toArray c.root.decl.locals.length
  exact (law.parallel (w := boot.2) inputs world.2 replies transfers world.1 schedule).2.1.receipts

theorem Covered.callable {c : EntryChecks graph name} {s : Storage} (claim : s.Covered c)
    (resolved : graph.findProc? name = some proc) (inputs : Inputs graph.records proc.decl args)
    (world : s.Initial args m)
    (ran : Scheduler.callable graph proc args policy fuel m = .ok (out,n)) :
    s.Post graph.records proc.decl args m (outcome out) n := by
  by_cases used : graph.procs.any Capabilities.usesSchedule = true
  · cases s with
    | frame => exact Execution.callable c claim resolved inputs world ran
    | scopedPool =>
      obtain ⟨a,_,ok⟩ := claim
      cases eq : a.linear with
      | error e => rw [eq] at ok; contradiction
      | ok law =>
        cases Option.some.inj (a.arena.resolved.symm.trans resolved)
        simp only [Scheduler.callable, used, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at ran
        obtain ⟨_, _, run⟩ := Result.bind_ok ran
        obtain ⟨result, step, eq⟩ := Result.bind_ok run
        cases eq
        exact scopedSchedule law inputs world step
  · have step : Machine.exec graph policy fuel (Machine.frame proc args) [] m = .ok (out,n) := by
      simpa [Scheduler.callable,used] using ran
    exact claim.run resolved inputs world (Accounted.closed s graph) Ownership.durable_closed
      (Provider.Execution.of_exec (host := ()) step)

end Storage
end ViveProofs.Execution
