-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.FlowTrace
import Vive.Core.Check.Flow.Edits

/-! Reconstruct the latest expanded input at every PC from the
    actual visit history. The compiler materializes just the joins
    it needs. Snapshots capture the promoted input at each visited PC. -/

namespace Vive.Core.Check.Flow

open Analysis.Worklist

abbrev Event (α : Type) := Front Edge (Tables α)
abbrev Arrivals := Nat → Option Payload

def absent : Arrivals := fun _ => none

def install (atPC : Arrivals) (pc : Nat) (v : Payload) : Arrivals := fun i =>
  if pc = i then some v else atPC i

def remember (c : Config) (atPC : Arrivals) (event : Event α) : Arrivals :=
  let (pc,recv) := event.input
  match enter c pc event.state.1[pc]! recv with
  | .ok (some v) => install atPC pc v
  | _ => atPC

def latest (c : Config) (history : List (Event α)) := history.foldl (remember c) absent

def summarize (c : Config) (summary : Summary α) (pc : Nat) (v : Payload) :=
  let state := promote c c.code[pc]! v
  summary pc state.live state.occupancy state.cleanup

/-- An inductive invariant can refer to the reconstructed source
    inputs independently of the checker's memoization policy. -/
theorem maintain {summary : Summary α}
    (P : List Edge → Tables α → Arrivals → Prop)
    (run : Run (visit c summary) queue rows history (.ok out)) (start : P queue rows absent)
    (stable : ∀ input rest state table pending next,
      P (input :: rest) state table → visit c summary input rest state = .ok (pending,next) →
      P pending next (remember c table ⟨input,rest,state⟩)) : P [] out (latest c history) := by
  have consume {queue rows history result} (ran : Run (visit c summary) queue rows history result)
      (accept : result = .ok out) (table) (good : P queue rows table) :
      P [] out (history.foldl (remember c) table) := by
    induction ran generalizing table with
    | empty => cases Except.ok.inj accept; exact good
    | failed => contradiction
    | step hit _ ih => exact ih accept _ (stable _ _ _ _ _ _ good hit)
  exact consume run rfl absent start

structure Observes (c : Config) (summary : Summary α) (rows : Tables α) (v : Arrivals) : Prop where
  width : rows.1.size = c.code.size
  size : rows.2.size = c.code.size
  memo : ∀ pc < c.code.size, rows.1[pc]! = if retains c pc then (v pc).map Payload.live else none
  projected : ∀ pc < c.code.size, rows.2[pc]! = (v pc).map (summarize c summary pc)

theorem Observes.empty : Observes c summary (Flow.empty c.code.size) absent := by
  constructor <;> first | solve | simp [Flow.empty] | intro pc hi; simp [Flow.empty,absent,getElem!_def,hi]

theorem Observes.snapshot (seen : Observes c summary state inputs) (h : pc < c.code.size) :
    state.2[pc]? = some ((inputs pc).map (summarize c summary pc)) := by
  have valid : pc < state.2.size := seen.size.symm ▸ h
  rw [← seen.projected pc h, getElem!_pos state.2 pc valid, getElem?_pos state.2 pc valid]

theorem Observes.set (seen : Observes c summary state inputs) (pc : Nat) (row : Payload) :
    Observes c summary
      (if retains c pc then state.1.set! pc (some row.live) else state.1,
        state.2.set! pc (some (summarize c summary pc row))) (install inputs pc row) := by
  constructor
  · split <;> simp [Array.set!,seen.width]
  · simp [Array.set!,seen.size]
  · intro i hi
    by_cases eq : pc = i
    · subst pc
      cases r : retains c i <;> simp only [r,Bool.false_eq_true,if_true,if_false,set_cell] <;> simp [r,install,set_cell,seen.width,hi,seen.memo i hi]
    cases r : retains c pc <;> simp only [r,Bool.false_eq_true,if_true,if_false,set_cell] <;> simp [r,install,set_cell,eq,seen.memo i hi]
  intro i hi
  by_cases eq : pc = i
  · subst pc; rw [set_cell]; simp [install,set_cell,seen.size,hi]
  rw [set_cell]; simp [install,set_cell,eq,seen.projected i hi]

theorem Observes.visit (seen : Observes c summary state table) (hit : Flow.visit c summary input rest state = .ok (queue,out)) :
    Observes c summary out (remember c table ⟨input,rest,state⟩) := by
  obtain ⟨pc,v⟩ := input
  obtain ⟨r,s⟩ := state
  rcases (visit_iff ..).mp hit with ⟨skip,_,rfl⟩ | ⟨next,accepted,_,rfl⟩
  · simpa [remember,skip] using seen
  simp only [remember,accepted]
  exact seen.set pc next

theorem observes (run : Run (visit c summary) queue (empty c.code.size) history (.ok out)) :
    Observes c summary out (latest c history) :=
  maintain (fun _ => Observes c summary) run Observes.empty (fun _ _ _ _ _ _ seen hit => seen.visit hit)

def prior (c : Config) (t : Arrivals) (pc : Nat) : Option Live :=
  if pc < c.code.size ∧ retains c pc then (t pc).map Payload.live else none

theorem Observes.prior (h : Observes c summary state t) : state.1[pc]! = Flow.prior c t pc := by
  unfold Flow.prior
  by_cases valid : pc < c.code.size
  · simpa [valid] using h.memo pc valid
  have past : ¬pc < state.1.size := by rwa [h.width]
  rw [getElem!_def,getElem?_neg state.1 pc past]
  simp [valid]; rfl

theorem prior_hit (old : prior c t pc = some row) : ∃ v, t pc = some v ∧ v.live = row := by
  unfold prior at old
  split at old <;> try contradiction
  simpa using old

/-- One successful step viewed through its input table. At a
    non-memoized site the previous expansion is still observable
    in the history, independently of the join decision. -/
inductive Move (c : Config) : List Edge → Arrivals → List Edge → Arrivals → Prop where
  | skip (none_ : enter c pc (prior c t pc) input = .ok none) :
    Move c ((pc,input)::rest) t rest t
  | issue (picked : enter c pc (prior c t pc) input = .ok (some next))
      (send : Sent c pc (promote c c.code[pc]! next) c.code[pc]! additions) :
    Move c ((pc,input)::rest) t (arrange c additions rest) (install t pc next)

theorem Observes.move (seen : Observes c summary state table)
    (hit : Flow.visit c summary input rest state = .ok (queue,out)) :
    Move c (input::rest) table queue (remember c table ⟨input,rest,state⟩) := by
  obtain ⟨pc,v⟩ := input
  obtain ⟨r,s⟩ := state
  have h : r[pc]! = Flow.prior c table pc := seen.prior
  rcases (visit_iff ..).mp hit with ⟨skip,rfl,_⟩ | ⟨joined,yes,send,_⟩
  · simp only [remember,skip]
    exact .skip (h ▸ skip)
  obtain ⟨more,send,rfl⟩ := send
  obtain ⟨add,sent,rfl⟩ := emitted send
  simp only [remember,yes,List.append_nil]
  exact .issue (h ▸ yes) sent

theorem maintain_inputs (P : List Edge → Arrivals → Prop)
    (run : Run (visit c summary) queue (empty c.code.size) history (.ok out))
    (start : P queue absent) (step : ∀ a t b u, Move c a t b u → P a t → P b u) :
    P [] (latest c history) := by
  have all := maintain (fun q rows states => Observes c summary rows states ∧ P q states) run
    ⟨Observes.empty,start⟩ (by
      intro _ _ _ _ _ _ ⟨seen,ok⟩ hit
      exact ⟨seen.visit hit,step _ _ _ _ (seen.move hit) ok⟩)
  exact all.2

end Vive.Core.Check.Flow
