-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Runnable.Plan
import Vive.Core.Reference.Interleaving.Authority.Hosted
import Vive.Core.Reference.Interleaving.UnwindProof
import Vive.Core.Reference.FrameOccupancy.Arena.Visits
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Execution
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Execution

/-! Progress of the initialized scheduler. Every finite prefix has a
    next transition for every tick and launch choice. An explicit wait
    is a transition and may be repeated for arbitrarily many ticks. -/
namespace Vive.Core.Reference.Interleaving.Runnable

open FrameOccupancy.Composition (Inputs Failure)
open Ownership (Asset)
open Ownership.Arena (pending)

def grants (q : CheckedProc) := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model

def boot (q : CheckedProc) (args : Slots) (mem : Memory) := Authority.boot q args (grants q) mem 17

private theorem width : Widths (boot q args mem).1 := by
  refine ⟨?_,.nil⟩
  simp [boot,Authority.boot,Machine.frame,entrySlots,Scheduler.privateBanks,System.initial]

private theorem member {p : Checked} (resolved : p.findProc? name = some q) : q ∈ p.procs :=
  List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ resolved)

structure Certificate (src : Program) (p : Checked) (q : CheckedProc) (names : List String) where
  operands : Plan src p names
  authority : Authority.Plan p
  member : q ∈ p.procs
  fresh : q.decl.capabilities.entry.model = (grants q).entry

def certify (src : Program) (p : Checked) (name : String) (q : CheckedProc) (names : List String)
    (resolved : p.findProc? name = some q) (auth : Authority.Plan p) : Except Failure (Certificate src p q names) := do
  let operands ← check src p names
  if fresh : q.decl.capabilities.entry.model == (grants q).entry then
    return ⟨operands.down,auth,member resolved,eq_of_beq fresh⟩
  throw ⟨name,none,"entry requires protocol grants in an intermediate state"⟩

def Progress (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (q : CheckedProc)
    (args : Slots) (mem : Memory) (driver : Hosted.Driver σ) (host : σ) (admit : Nat → Scheduler.Activation → Bool) :=
  Throughout p cfg policy driver (boot q args mem).1 (boot q args mem).2 host admit

variable {p : Checked} {driver : Hosted.Driver σ} {host : σ}

theorem Certificate.progress (ok : Certificate src p q names) (driverOk : Accepts p names driver)
    (visits : ∀ {task v after ticks},
      Hosted.run driver p cfg policy (boot q args mem).1 ((boot q args mem).2,host) ticks admit = .ok (task,v,after) →
        ∀ {path a}, Hosted.focus path task = some a → Hosted.Visits src p names policy q args task) :
    Progress p cfg policy q args mem driver host admit := by
  intro ticks task v after ran
  obtain ⟨valid,history⟩ := Authority.after_hosted ok.authority ok.member ok.fresh mem args 17 ran
  exact ok.operands.available driverOk (width.run ran) (valid.runnable history.world) (visits ran)

theorem localProviders (all : p.procs.all (·.decl.nativeLeaf.isNone)) :
    Hosted.Respondent p names driver ∧ Accepts p names driver := by
  have no {q : CheckedProc} (seen : q ∈ p.procs) : q.decl.nativeLeaf.isSome = false := by
    simpa using List.all_eq_true.mp all q seen
  constructor
  · intro _ _ _ resolved foreign
    rw [no (member resolved)] at foreign
    contradiction
  · intro _ known foreign
    obtain ⟨_,_,resolved⟩ := known
    rw [no (member resolved)] at foreign
    contradiction

theorem ordinary (scope : Hosted.Certificate src p name) (ok : Certificate src p scope.proc scope.frame.names)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (answers : Hosted.Respondent p scope.frame.names driver) (accepts : Accepts p scope.frame.names driver) :
    Progress p cfg policy scope.proc args mem driver host admit := by
  apply ok.progress accepts
  intro _ _ _ _ ran _ _
  exact fun _ => (Hosted.prefixes (c := scope) typed answers ran).1.visits scope.control

theorem unwind (scope : Hosted.Unwind src p name) (ok : Certificate src p scope.proc scope.frame.names)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (answers : Hosted.Respondent p scope.frame.names driver) (accepts : Accepts p scope.frame.names driver) :
    Progress p cfg policy scope.proc args mem driver host admit := by
  apply ok.progress accepts
  intro _ _ _ _ ran _ _
  exact Hosted.Unwind.visits (scope.prefixes typed answers ran)

/-- Entry grants cover every attempted arena access in a successful prefix. -/
def AuthorizedPrefixes (tags : Ownership.Arena.Tags) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (q : CheckedProc) (args : Slots) (mem : Memory) (driver : Hosted.Driver σ)
    (host : σ) (admit : Nat → Scheduler.Activation → Bool) :=
  ∀ ticks, (Hosted.run driver p cfg policy (boot q args mem).1 ((boot q args mem).2,host) ticks admit).isOk →
    Ownership.Arena.Authorized tags driver p cfg policy admit (boot q args mem).1 ((boot q args mem).2,host) ticks

theorem destinations (scope : Ownership.Arena.Certificate src p name) (ok : Certificate src p scope.root scope.names)
    (control : Hosted.Control p scope.names) (typed : FrameOccupancy.Composition.Inputs p.records scope.root.decl args)
    (answers : Hosted.Respondent p scope.names driver) (accepts : Accepts p scope.names driver)
    (store : Ownership.Arena.Valid p.records tags mem) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity mem ≤ mem.held)
    (permissions : AuthorizedPrefixes tags p cfg policy scope.root args mem driver host admit) :
    Progress p cfg policy scope.root args mem driver host admit := by
  apply ok.progress accepts
  intro _ _ _ ticks ran _ _ _
  have allowed := permissions ticks (by rw [ran]; rfl)
  exact (scope.parallel (w := (boot scope.root args mem).2) control typed store answers accounted funds allowed ran).1.visits control

theorem linear (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Linear.Certificate scope)
    (ok : Certificate src p scope.root scope.names) (typed : FrameOccupancy.Composition.Inputs p.records scope.root.decl args)
    (answers : Hosted.Respondent p scope.names driver) (accepts : Accepts p scope.names driver)
    (closed : Ownership.Arena.Linear.Closed mem) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity ≤ mem.held) :
    Progress p cfg policy scope.root args mem driver host admit := by
  apply ok.progress accepts
  intro _ _ _ _ ran _ _ _
  exact (law.parallel (w := (boot scope.root args mem).2) typed closed answers accounted funds ran).1.visits law.control

/-- An open arena requires authorization only for the supplied views and
    tickets. Each successful prefix derives the live reservation ledger
    for the next selected worker, including two views of the same pool. -/
theorem «scoped» (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Scoped.Certificate scope)
    (ok : Certificate src p scope.root scope.names) (typed : FrameOccupancy.Composition.Inputs p.records scope.root.decl args)
    (answers : Hosted.Respondent p scope.names driver) (accepts : Accepts p scope.names driver)
    (available : Ownership.Arena.Scoped.Available tags scope.root.decl args mem)
    (store : Ownership.Arena.Valid p.records tags mem) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity mem ≤ mem.held) :
    Progress p cfg policy scope.root args mem driver host admit := by
  apply ok.progress accepts
  intro _ _ _ _ ran _ _ _
  obtain ⟨_,_,_,live,_⟩ := law.authorized (w := (boot scope.root args mem).2) typed available.initial
    store answers accounted funds ran
  exact live.forest.visits law.control

end Vive.Core.Reference.Interleaving.Runnable
