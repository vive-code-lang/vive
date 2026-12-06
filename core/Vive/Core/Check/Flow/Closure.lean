-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Schedule

/-! A completed source flow table subsumes its entry and all
    children of its latest expansions. At joins, subsumption follows
    from the merge law. At transient instructions it follows from
    single-issuer scheduling, even when the graph contains loops. -/
namespace Vive.Core.Check.Flow

/-- A frame order can be restricted to an inductive set of inputs.
    This allows a declarative solution to supply the upper bounds. -/
structure FrameOrder (c : Config) where
  valid : Nat → Live → Prop
  le : Live → Live → Prop
  refl : ∀ {pc s}, valid pc s → le s s
  trans : ∀ {s t u}, le s t → le t u → le s u
  merge : ∀ {pc s t u}, valid pc s → valid pc t → joinLive c.slots s t = .ok u →
    valid pc (u.getD s) ∧ le s (u.getD s) ∧ le t (u.getD s)
  sends : ∀ {pc v xs}, valid pc v.live → Issues c pc v xs → ∀ e ∈ xs, valid e.1 e.2.live

def Subsumes (le : Live → Live → Prop) (t : Arrivals) (e : Edge) :=
  ∃ v, t e.1 = some v ∧ le e.2.live v.live

def Closed (c : Config) (le : Live → Live → Prop) (seed : Payload) (t : Arrivals) :=
  ∀ e, Demand c seed t e → Subsumes le t e

theorem Closed.entry (h : Closed c le seed t) : Subsumes le t (0,seed) := h _ .entry

theorem Closed.send (h : Closed c le seed t) (found : t pc = some v) (sent : Issues c pc v xs) (mem : e ∈ xs) :
    Subsumes le t e := h e (.sent found sent mem)

def ValidTable (order : FrameOrder c) (table : Arrivals) := ∀ pc v, table pc = some v → order.valid pc v.live

private theorem prior_kept {t : Arrivals} (inside : pc < c.code.size) (keep : retains c pc) (row : t pc = some v) :
    prior c t pc = some v.live := by simp [prior,inside,keep,row]

private theorem FrameOrder.skips (order : FrameOrder c) (ok : ValidTable order t) (input : order.valid pc recv.live)
    (hit : enter c pc (prior c t pc) recv = .ok none) : Subsumes order.le t (pc,recv) := by
  obtain ⟨_,old,merge⟩ := skipped hit
  obtain ⟨v,found,rfl⟩ := prior_hit old
  exact ⟨v,found,(order.merge (ok _ _ found) input merge).2.2⟩

private theorem FrameOrder.issues (order : FrameOrder c)
    (ok : ValidTable order t) (input : order.valid pc recv.live)
    (hit : enter c pc (prior c t pc) recv = .ok (some next)) :
    order.valid pc next.live ∧ order.le recv.live next.live ∧
      (pc < c.code.size → retains c pc → ∀ v, t pc = some v → order.le v.live next.live) := by
  rcases entered hit with ⟨none_,rfl⟩ | ⟨_,old,merge⟩
  · refine ⟨input,order.refl input,fun inside keep v hv => ?_⟩
    rw [prior_kept inside keep hv] at none_
    contradiction
  obtain ⟨v,found,rfl⟩ := prior_hit old
  obtain ⟨good,prev,incoming⟩ := order.merge (ok _ _ found) input merge
  exact ⟨good,incoming,fun _ _ _ h => (Option.some.inj (found.symm.trans h)) ▸ prev⟩

private structure Supported (order : FrameOrder c) (pending : List Edge) (table : Arrivals) : Prop where
  inputs : ∀ e ∈ pending, order.valid e.1 e.2.live
  latest : ValidTable order table

private theorem Supported.start {order : FrameOrder c} (ok : order.valid 0 seed.live) :
    Supported order [(0,seed)] absent := ⟨by simpa,by simp [ValidTable,absent]⟩

private theorem Supported.advance {order : FrameOrder c} (step : Move c a t b u) (old : Supported order a t) :
    Supported order b u := by
  cases step with
  | skip => exact ⟨fun _ h => old.inputs _ (List.mem_cons_of_mem _ h),old.latest⟩
  | @issue pc t recv next xs rest hit sent =>
    have good := (order.issues old.latest (old.inputs _ List.mem_cons_self) hit).1
    constructor
    · intro e member
      rcases List.mem_append.mp ((arrange_perm ..).mem_iff.mp member) with new | kept
      · exact order.sends good sent e new
      exact old.inputs _ (List.mem_cons_of_mem _ kept)
    intro ix value h
    by_cases eq : pc = ix
    · subst ix; simp [install] at h; subst value; exact good
    simp [install,eq] at h
    exact old.latest _ _ h

theorem valid_inputs (order : FrameOrder c) (start : order.valid 0 seed.live)
    (run : Analysis.Worklist.Run (visit c summary) [(0,seed)] (empty c.code.size) history (.ok out)) :
    ValidTable order (latest c history) :=
  (maintain_inputs (Supported order) run (Supported.start start) (fun _ _ _ _ => Supported.advance)).latest

private structure Duties (order : FrameOrder c) (seed : Payload) (pending : List Edge) (table : Arrivals) : Prop
    extends Supported order pending table where
  need : ∀ e, Demand c seed table e → e ∈ pending ∨ Subsumes order.le table e

private theorem Duties.initial {order : FrameOrder c} (ok : order.valid 0 seed.live) : Duties order seed [(0,seed)] absent := by
  refine ⟨Supported.start ok,?_⟩
  intro e h
  cases h with
  | entry => exact .inl List.mem_cons_self
  | sent found => cases found

private theorem Duties.advance {order : FrameOrder c} (route : Routes c) (schedule : Scheduled c seed a t)
    (step : Move c a t b u) (old : Duties order seed a t) : Duties order seed b u := by
  refine ⟨old.toSupported.advance step,?_⟩
  cases step with
  | skip hit =>
    intro e needed
    rcases old.need e needed with member | there
    · rcases List.mem_cons.mp member with rfl | more
      · exact .inr (order.skips old.latest (old.inputs _ List.mem_cons_self) hit)
      exact .inl more
    exact .inr there
  | @issue pc t recv next xs rest hit sent =>
    have valid := route.valid (schedule.pending _ List.mem_cons_self)
    obtain ⟨_,recvFits,stored⟩ := order.issues old.latest (old.inputs _ List.mem_cons_self) hit
    have accepted : Subsumes order.le (install t pc next) (pc,recv) := ⟨next,by simp [install],recvFits⟩
    intro e needed
    rw [(arrange_perm ..).mem_iff]
    rcases Demand.created sent needed with new | had
    · exact .inl (List.mem_append_left _ new)
    rcases old.need e had with member | ⟨v,found,fits⟩
    · rcases List.mem_cons.mp member with rfl | more
      · exact .inr accepted
      exact .inl (List.mem_append_right _ more)
    right
    by_cases same : pc = e.1
    case neg => exact ⟨v,by simp [install,same,found],fits⟩
    by_cases keep : retains c pc
    · exact ⟨next,by simp [install,same],order.trans fits (stored valid keep v (same.symm ▸ found))⟩
    have demand := schedule.fresh _ List.mem_cons_self keep
    have eq := Demand.unique route schedule.visited demand had same keep
    exact eq ▸ accepted

/-- Every edge sent by a final input is included at its destination.
    The proof follows the ordinary reader, without a second traversal
    or a local monotonicity assumption on operation transfer. -/
theorem closes (route : Routes c) (order : FrameOrder c) (start : order.valid 0 seed.live)
    (run : Analysis.Worklist.Run (visit c summary) [(0,seed)] (empty c.code.size) history (.ok out)) :
    ValidTable order (latest c history) ∧ Closed c order.le seed (latest c history) := by
  have all := maintain_scheduled route (Duties order seed) run (Duties.initial start)
    (fun _ _ _ _ => Duties.advance route)
  exact ⟨all.latest,fun e need => (all.need e need).resolve_left (by simp)⟩

end Vive.Core.Check.Flow
