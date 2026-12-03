-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Execution
import ViveProofs.Execution

/-! The caller's resource contract depends on the storage used by the
    entry. A pool created and recovered inside the entry can hold assets
    between two operations. Its closed boundaries give the same public
    ownership ledger as a frame without destinations. A caller that shares
    its own pools can retain the credits for cells outside the callee. -/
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
  | sharedPools
  deriving Repr, DecidableEq

namespace Storage

/-- A coverage witness applies to the actual selected runner. The scoped
    pool reader certifies both the serial and the scheduled machine. -/
def Covered (s : Storage) (c : EntryChecks graph root) : Prop :=
  match s with
  | .frame => Covers c
  | .scopedPool => ∃ a, c.arena = some (.ok a) ∧ a.linear.isOk
  | .sharedPools => ∃ a, c.arena = some (.ok a) ∧ a.scoped.isOk

private def selectPool (c : EntryChecks graph root) (reason : String) :
    Result {s : Storage // s.Covered c} :=
  match h : c.arena with
  | none => .error reason
  | some (.error e) => .error e
  | some (.ok a) =>
    match cert : a.linear with
    | .ok _ => .ok ⟨.scopedPool,a,h,by rw [cert]; rfl⟩
    | .error _ =>
      match shared : a.scoped with
      | .ok _ => .ok ⟨.sharedPools, a, h, by rw [shared]; rfl⟩
      | .error reason => .error reason

/-- Use the ordinary frame contract whenever available. Otherwise ask
    which pool discipline is established by the destination checker. -/
def select (c : EntryChecks graph root) : Result {s : Storage // s.Covered c} :=
  match dispatch c with
  | .ok plain => .ok ⟨.frame,plain.down⟩
  | .error why => selectPool c why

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
    | scopedPool | sharedPools =>
      obtain ⟨a,found,ok⟩ := h
      unfold select
      split <;> try rfl
      unfold selectPool
      split <;> try {simp_all}
      rename_i other selected
      cases Except.ok.inj (Option.some.inj (found.symm.trans selected))
      split
      · rfl
      split
      · rfl
      simp_all [Except.isOk, Except.toBool]

/-- Input capacity must cover the caller's assets. The scoped pool proof
    starts at the boundary of a call that opens its own pool. For shared
    pools the incoming slots must carry the actual credits they identify,
    and capacity covers both passed and pending payloads. -/
def Initial (s : Storage) (records : List Record) (d : Proc) (args : Slots) (m : Memory) : Prop :=
  match s with
  | .frame => Asset.capacity.frame args ≤ m.held
  | .scopedPool => Asset.capacity.frame args ≤ m.held ∧ Linear.Closed m
  | .sharedPools => Asset.capacity.frame args + pending .capacity m ≤ m.held ∧
      ∃ tags, Valid records tags m ∧ Scoped.Available tags d args m

/-- A provider must supply typed results and balance assets with its
    caller. Its accesses do not mutate an active destination store. -/
def Accounted (s : Storage) (graph : Checked) (oracle : Provider.Oracle σ) : Prop :=
  match s with
  | .frame => Ownership.Accounted graph oracle
  | .scopedPool | .sharedPools => Ownership.Arena.Accounted graph oracle

theorem Accounted.closed (s : Storage) (graph : Checked) : s.Accounted graph (@Provider.closed σ) := by
  cases s with
  | frame => exact Ownership.Accounted.closed
  | scopedPool | sharedPools => exact ⟨Ownership.Accounted.closed,fun _ _ _ _ _ _ reply => reply.elim⟩

/-- The public frame and the pending payloads together account for resources
    before and after the call. Preparing a pool creates its internal handle,
    and recovering the pool consumes that handle. Every reservation credit
    left with the caller still belongs to the caller. -/
structure PoolLedger (records : List Record) (d : Proc) (args : Slots) (m : Memory)
    (ok : Bool) (slots : Slots) (n : Memory) : Prop where
  assets : Ledger (fun a => a.frame args + pending a m + handles a n) m
    (fun a => publicAssets d (some (ok,slots)) a + pending a n + handles a m) n
  accounts : ∀ tags outside, Valid records tags m → Scoped.Initial tags d args m outside →
    ∃ later, Scoped.Extends m tags n later ∧ Valid records later n ∧ Scoped.Initial later d slots n outside

/-- A scoped pool has been recovered by either ordinary return. Shared
    pools remain well-formed and carry the reserved cells of both parties. -/
def Post (s : Storage) (records : List Record) (d : Proc) (args : Slots) (m : Memory)
    (out : Option (Bool × Slots)) (n : Memory) : Prop :=
  match s with
  | .frame => Exit records d args m out n
  | .scopedPool => Exit records d args m out n ∧ out.isSome ∧ Linear.Closed n
  | .sharedPools => ∃ ok slots, out = some (ok,slots) ∧ Outputs records d args ok slots ∧
      PoolLedger records d args m ok slots n

/-- On both ordinary return edges the public parameter slots have their
    declared shapes and preserve the origins of nested loans. -/
theorem Post.outputs {s : Storage} (post : s.Post records d args m (some (ok,slots)) n) :
    Outputs records d args ok slots := by
  cases s with
  | frame => exact Exit.outputs post ok slots rfl
  | scopedPool => exact post.1.outputs ok slots rfl
  | sharedPools =>
    obtain ⟨_, _, same, returns, _⟩ := post
    cases same
    exact returns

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

private theorem sharedExit {p : Checked} {q : CheckedProc}
    (world : Initial .sharedPools p.records q.decl args m)
    (done : ∀ tags outside, Valid p.records tags m → Scoped.Initial tags q.decl args m outside →
      Scoped.Completed p q args outside tags m stop n) :
    Post .sharedPools p.records q.decl args m (outcome stop) n := by
  obtain ⟨tags, valid, available⟩ := world.2
  have first := done _ _ valid available.initial
  obtain ⟨_, _, _, ok, slots, rfl, returned, _⟩ := first.result
  refine ⟨ok, slots, rfl, returned, ?_, ?_⟩
  · simp only [publicAssets_return returned]
    exact ledger first.balance first.receipts
  · intro tags outside valid initial
    obtain ⟨later, extends_, kept, _, _, same, _, rights⟩ := (done tags outside valid initial).result
    cases same
    exact ⟨later, extends_, kept, rights, initial.2⟩

private theorem sharedLaw {c : EntryChecks graph name} (claim : Covered .sharedPools c) :
    ∃ orig : Ownership.Arena.Certificate (Vive.Compiler.Inspect.declarations graph) graph name,
      Nonempty (Scoped.Certificate orig) := by
  obtain ⟨a, _, ok⟩ := claim
  cases cert : a.scoped with
  | ok law => exact ⟨a.arena, ⟨law⟩⟩
  | error reason => rw [cert] at ok; contradiction

theorem Covered.run {c : EntryChecks graph name} {s : Storage} (claim : s.Covered c)
    (resolved : graph.findProc? name = some proc) (inputs : Inputs graph.records proc.decl args)
    (world : s.Initial graph.records proc.decl args m) (providers : s.Accounted graph oracle) (durable : Ownership.Durable oracle)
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
  | sharedPools =>
    obtain ⟨orig, ⟨law⟩⟩ := sharedLaw claim
    cases Option.some.inj (orig.resolved.symm.trans resolved)
    exact sharedExit world (fun _ _ valid h => law.provider inputs h valid world.1 providers durable ran)

open Reference.Interleaving in
private theorem scopedSchedule {c : Ownership.Arena.Certificate src p entry} (law : Linear.Certificate c)
    (inputs : Inputs p.records c.root.decl args) (world : Initial .scopedPool p.records c.root.decl args m)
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
    (world : s.Initial graph.records proc.decl args m)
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
    | sharedPools =>
      obtain ⟨orig, ⟨law⟩⟩ := sharedLaw claim
      cases Option.some.inj (orig.resolved.symm.trans resolved)
      exact sharedExit world (fun _ _ valid h => law.callable inputs h valid world.1 ran)
  · have step : Machine.exec graph policy fuel (Machine.frame proc args) [] m = .ok (out,n) := by
      simpa [Scheduler.callable,used] using ran
    exact claim.run resolved inputs world (Accounted.closed s graph) Ownership.durable_closed
      (Provider.Execution.of_exec (host := ()) step)

end Storage
end ViveProofs.Execution
