-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Banks.Emission
import Vive.C.Service.Runtime
import Vive.Core.Effects.Execution
import ViveProofs.Concurrency.Workers
import ViveProofs.Concurrency.Locality
import ViveProofs.Concurrency.Confluence
import ViveProofs.Concurrency.Interference
import ViveProofs.Concurrency.Bridge
import ViveProofs.Concurrency.Communication.Agreement
import ViveProofs.Concurrency.Communication.Service
import ViveProofs.Concurrency.External
import ViveProofs.Concurrency.Fairness
import ViveProofs.Concurrency.Interference.Choices
import ViveProofs.Concurrency.WorkerProgress

/-! ## Scoped progress (VC-008, VC-010)

The wait checker explores a graph compressed across actor-local paths.
A schedule here takes single instructions in the effect network of the
selected Core procedure. We count provider interactions, launch attempts,
retirements and rejoins. An arbitrary number of local instructions can
separate them. The wait limit is a count of reachable blocked vertices
in the compressed graph. It applies to every finite interval and every
choice of actors, including refusal branches. -/
namespace ViveProofs.Concurrency

open Vive.Core.Effects
open Progress (Network World History Step Interactions Tracks Projects Visited blockedChannel)
open Vive.Analysis.Reachable

variable {C : Type} {m : Network C}

/-- The list records the state after each literal instruction. The last
    index counts the interactions those instructions perform. -/
inductive Schedule (m : Network C) : World C → List (World C) → Nat → Prop
  | stop : Schedule m w [] 0
  | next {move : Step m w v} (count : Interactions move n)
      (rest : Schedule m v states k) : Schedule m w (v::states) (n+k)

theorem Schedule.visits (trace : Schedule m start states n) (beginning : History m start)
    (seen : v ∈ start::states) : History m v := by
  induction trace with
  | stop => cases List.mem_singleton.mp seen; exact beginning
  | @next _ _ _ _ _ move _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | after
    · exact beginning
    · exact ih (.step beginning move) after

/-- Every actor currently requesting a channel send or receive can take
    at least one of its modeled replies, including ordinary refusal. -/
def ChannelsReady (m : Network C) (w : World C) :=
  ∀ who pc e y n, w.actors.lookup who = some (.run pc) → m.head pc = .act e y n →
    (e.wait = .send ∨ e.wait = .receive) → ∃ reply rest, Progress.event w.resources who e = .ok (reply::rest)

/-- Every finite interval with this many interactions contains a state
    in which all pending channel sends and receives are enabled. -/
def ClearsWithin (m : Network C) (limit : Nat) : Prop :=
  ∀ start states n, History m start → Schedule m start states n → limit ≤ n →
    ∃ v ∈ start::states, ChannelsReady m v

private theorem matched_wait (h : Progress.Matched m xs ys) (r : Progress.Resources) :
    blockedChannel m ⟨xs,r⟩ = blockedChannel m ⟨ys,r⟩ := by
  cases empty : r.channels.isEmpty
  case true => simp [blockedChannel,empty]
  induction h with
  | nil => rfl
  | cons delay _ ih =>
    simp only [blockedChannel,empty,Bool.not_false,Bool.true_and,List.any_cons] at *
    rw [delay.same_event,ih]

private theorem tracked_wait (h : Tracks m u v) : blockedChannel m u = blockedChannel m v := by
  cases u; cases v; cases h.same
  exact matched_wait h.actors _

/-- Number of blocked vertices at or below the current rank. -/
private def remaining (blocked : List α) (rank : α → Nat) (w : α) : Nat :=
  (blocked.filter (fun x => rank x ≤ rank w)).length

private theorem remaining_le (blocked : List α) (rank : α → Nat) (h : rank u ≤ rank v) :
    remaining blocked rank u ≤ remaining blocked rank v := by
  induction blocked with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    by_cases left : rank a ≤ rank u
    · simp [remaining,left,Nat.le_trans left h] at *
      exact ih
    · by_cases right : rank a ≤ rank v <;> simp [remaining,left,right] at * <;> omega

private theorem remaining_lt {blocked : List α} (here : v ∈ blocked) (rank : α → Nat) (h : rank u < rank v) :
    remaining blocked rank u < remaining blocked rank v := by
  induction blocked with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp here with rfl | later
    · have le := remaining_le rest rank (Nat.le_of_lt h)
      simp [remaining,Nat.not_le_of_gt h] at *
      omega
    · have lt := ih later
      by_cases left : rank a ≤ rank u
      · simpa [remaining,left,Nat.le_trans left (Nat.le_of_lt h)] using lt
      · by_cases right : rank a ≤ rank v <;> simp [remaining,left,right] at * <;> omega

variable [DecidableEq C] [Hashable C]

private theorem ready (accepted : Progress.certify m = .ok ()) (history : History m w)
    (clear : blockedChannel m w = false) : ChannelsReady m w := by
  intro who pc e y n pick head channel
  obtain ⟨xs,replies⟩ := history.replies accepted pick head
  cases xs with
  | cons a rest => exact ⟨a,rest,replies⟩
  | nil =>
    obtain ⟨_,_,row,_⟩ := List.lookup_eq_some_iff.mp pick
    have member : (who,Progress.Cursor.run pc) ∈ w.actors := by rw [row]; simp
    have blocked := Progress.blocked_of_disabled member head channel replies
    simp [blocked] at clear

/-- A computable threshold in units of interactions. -/
def waitLimit (m : Network C) : Vive.Core.Result Nat := do
  let worlds ← reachableFromRoots [m.initial] (Progress.successors m)
  return (worlds.filter (blockedChannel m)).length

private theorem count_lt (ok : Progress.certify m = .ok ()) (blocked : List (World C))
    (included : ∀ w, Visited m w → blockedChannel m w → w ∈ blocked)
    (rank : World C → Nat)
    (descending : ∀ u v, Visited m u → Progress.Edge m u v →
      blockedChannel m u → blockedChannel m v → rank v < rank u)
    (trace : Schedule m w states n) (all : ∀ v ∈ w::states, blockedChannel m v)
    (seen : Visited m u) (tracked : Tracks m u w) : n < remaining blocked rank u := by
  induction trace generalizing u with
  | stop =>
    have mem := included u seen ((tracked_wait tracked).symm ▸ all _ List.mem_cons_self)
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,by simp⟩)
  | @next w v n states k move count rest ih =>
    have now := (tracked_wait tracked).symm ▸ all w List.mem_cons_self
    obtain ⟨after,edge,matching⟩ := tracked.project ok seen count
    have tail : ∀ s ∈ v::states, blockedChannel m s :=
      fun s mem => all s (List.mem_cons_of_mem _ mem)
    have next := (tracked_wait matching).symm ▸ tail _ List.mem_cons_self
    have lt := ih tail (edge.visited seen) matching
    cases edge with
    | stay => simpa using lt
    | boundary e | interaction e =>
      have drops := remaining_lt (included u seen now) rank (descending u after seen e now next)
      omega

/-- After any prefix of a certified network, a segment that reaches the
    computed limit contains a state with no blocked channel operation.
    This covers even consecutive waits by different actors. -/
theorem certifiedWaitLimit (accepted : Progress.certify m = .ok ()) :
    ∃ limit, waitLimit m = .ok limit ∧ ClearsWithin m limit := by
  obtain ⟨worlds,ran⟩ := Progress.certified_states accepted
  let blocked := worlds.filter (blockedChannel m)
  refine ⟨blocked.length,by simp [waitLimit,ran,blocked]; rfl,?_⟩
  obtain ⟨rank,desc⟩ := Progress.channel_order accepted
  have falls : ∀ u v, Visited m u → Progress.Edge m u v →
      blockedChannel m u → blockedChannel m v → rank v < rank u := by
    rintro u v seen ⟨xs,step,hit⟩
    exact desc u xs v seen step hit
  have included : ∀ w, Visited m w → blockedChannel m w → w ∈ blocked := by
    intro w reached waiting
    exact List.mem_filter.mpr ⟨((reachableFromRoots_exact ran).2.1 w).mpr reached,waiting⟩
  intro start states n history trace enough
  apply Classical.byContradiction
  intro missing
  have all : ∀ v ∈ start::states, blockedChannel m v := by
    intro v member
    cases waiting : blockedChannel m v with
    | false => exact (missing ⟨v,member,ready accepted (trace.visits history member) waiting⟩).elim
    | true => rfl
  obtain ⟨u,seen,matching⟩ := history.tracked accepted
  have lt := count_lt accepted blocked included rank falls trace all seen matching
  have le : remaining blocked rank u ≤ blocked.length := List.length_filter_le _ _
  omega

/-- A lock may have to be acquired while holding another. Edges from
    different branches and different schedules belong to one relation. -/
def NeedsLock (m : Network C) (a b : Identity) :=
  ∃ w, History m w ∧ (a,b) ∈ Progress.orderEdges m w

private theorem acyclic (accepted : Progress.certify m = .ok ()) (a : Identity) :
    ¬Relation.TransGen (NeedsLock m) a a := by
  obtain ⟨rank,before⟩ := Progress.lock_order_steps accepted
  have edge : ∀ x y, NeedsLock m x y → rank x < rank y := by
    rintro x y ⟨w,h,mem⟩
    exact before w h (x,y) mem
  have path : ∀ x y, Relation.TransGen (NeedsLock m) x y → rank x < rank y := by
    intro x y h
    induction h with
    | single one => exact edge _ _ one
    | tail _ last ih => exact Nat.lt_trans ih (edge _ _ last)
  exact fun cycle => Nat.lt_irrefl _ (path a a cycle)

/-- The progress contract applies to arbitrary finite single-instruction
    histories. Child paths are unique and their parents await a join. An
    unfinished state always has a next step. The union of lock dependencies
    is acyclic, and channel waits clear within the computed limit. -/
structure ProgressSpec (m : Network C) : Prop where
  actors : ∀ w, History m w → Progress.WellNamed w.actors
  advances : ∀ w, History m w → Progress.complete w ∨ ∃ v, Step m w v
  locks : ∀ a, ¬ Relation.TransGen (NeedsLock m) a a
  channels : ∃ limit, waitLimit m = .ok limit ∧ ClearsWithin m limit

/-- A successful independent wait check establishes the progress contract
    for the instruction network read from the named Core procedure. -/
theorem certifiedProgress (accepted : (Control.certify graph entry).isOk) :
    ∃ proc, graph.procedure entry = .ok proc ∧ ProgressSpec (Control.network graph proc) := by
  cases q : Control.certify graph entry with
  | error _ => rw [q] at accepted; contradiction
  | ok cert =>
    exact ⟨cert.proc,cert.found,fun _ h => h.named,fun _ h => Progress.no_deadlock cert.closed h,
      acyclic cert.closed,certifiedWaitLimit cert.closed⟩

end ViveProofs.Concurrency
