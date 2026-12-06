-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.FlowTrace
import ViveProofs.Cost.Predecessors
import ViveProofs.Cost.Ranks
import ViveProofs.Cost.Workspace
import ViveProofs.ControlFlow

/-! Upper bounds on the actual source admission traversal, in the
    modes that retain all input states or only potential joins. -/
namespace ViveProofs.Cost.Admission

open Vive.Core
open Vive.Core.Check (Live)
open Vive.Core.Check.Flow
open Vive.Analysis.Worklist (Run)
open Memoization (Graph)

variable {α : Type}

private def score (slots : Array Slot) (rows : Array (Option Live)) (pc : Nat) :=
  ((rows[pc]?).join).elim (capacity slots.toList) (frame slots)

private def model (c : Config) (site : Nat → Prop) : Graph Edge (Tables α) where
  size := c.code.size
  targets := targets c.code
  pc := Prod.fst
  keeps := retains c
  rank rows := score c.slots rows.1
  height := capacity c.slots.toList
  valid x := site x.1 ∧ x.2.live.size = c.slots.size
  state := Rows c

private theorem sparse (c : Config) (h : c.predecessors = predecessors c.code) (site) :
    (model (α := α) c site).Sparse := by
  intro i hi keep
  change retains c i = false at keep
  change Memoization.Graph.seed i + parents c.code i ≤ 1
  have bound := predecessor_bound c.code i hi
  simp [retains,h] at keep
  omega

/-- An invariant covering the entry and all feasible successors.
    Unreachable instructions need no evidence. -/
structure Covered (c : Config) (site : Nat → Prop) : Prop where
  initial : site 0
  bound : ∀ i, site i → i < c.code.size
  edge : ∀ i, site i → ∀ j ∈ enabled c i c.code[i]!, site j

private theorem received {c : Config} {rows : Array (Option Live)} {pc : Nat} (ok : Inputs c rows)
    (hi : pc < rows.size) (incoming : input.live.size = c.slots.size)
    (take : enter c pc rows[pc]! input = .ok (some got)) :
    got.live.size = c.slots.size ∧ frame c.slots got.live < score c.slots rows pc := by
  simp only [score,getElem?_pos rows pc hi,Option.join]
  rcases entered take with ⟨missing,rfl⟩ | ⟨s,prior,hit⟩
  · rw [getElem!_pos rows pc hi] at missing
    rw [missing]
    exact ⟨incoming,frame_lt _ _⟩
  · rw [getElem!_pos rows pc hi] at prior
    rw [prior]
    exact join (ok.saved pc s (by simp [hi,prior])).1 hit

private def store (c : Config) (rows : Array (Option Live)) (pc : Nat) (input : Live) :=
  if retains c pc then rows.set! pc (some input) else rows

private theorem fits_store (c : Config) (rows : Array (Option Live)) (pc : Nat) (s : Live)
    (old : Inputs c rows) (size : s.size = c.slots.size) : Inputs c (store c rows pc s) := by
  unfold store
  split
  · refine ⟨by simpa [Array.set!] using old.size,?_⟩
    intro i live hit
    by_cases same : pc = i
    · subst i
      have hi := (Array.getElem?_eq_some_iff.mp hit).1
      simp [Array.set!] at hi
      simp [Array.set!,hi] at hit
      exact ⟨hit ▸ size,by assumption⟩
    · exact old.saved i live (by simpa [Array.set!,Array.getElem?_setIfInBounds,same] using hit)
  · exact old

private theorem score_store (c : Config) (rows : Array (Option Live)) (pc : Nat) (s : Live)
    (keep : retains c pc) (hi : pc < rows.size) :
    score c.slots (store c rows pc s) pc = frame c.slots s := by
  simp [score,store,keep,Array.set!,hi]

private theorem score_other (c : Config) (rows : Array (Option Live)) (pc : Nat) (s : Live)
    (ne : j ≠ pc) : score c.slots (store c rows pc s) j = score c.slots rows j := by
  unfold store
  split
  · simp [score,Array.set!,Array.getElem?_setIfInBounds,Ne.symm ne]
  · rfl

private theorem dispatch (c : Config) (summary : Summary α)
    (allow : ∀ pc op, c.possible pc op → op.canTakeFailure)
    (graph : Covered c site) :
    (model c site).Conforms (visit c summary) := by
  rintro ⟨pc,input⟩ tail ⟨rows,snap⟩ todo final ⟨here,known,valid⟩ state ok
  change pc < c.code.size at here
  change Inputs c rows ∧ snap.size = c.code.size at state
  obtain ⟨state,width⟩ := state
  have hi : pc < rows.size := state.size.symm ▸ here
  rcases (visit_iff ..).mp ok with ⟨_,rfl,rfl⟩ | ⟨got,joined,sent,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  obtain ⟨length,strict⟩ := received state hi valid joined
  obtain ⟨more,sent,rfl⟩ := sent
  obtain ⟨ys,sends,rfl⟩ := emitted sent
  have targets := sends.targets (allow pc)
  right
  simp only [List.append_nil]
  refine ⟨ys,arrange_perm .., ⟨fits_store c rows pc got.live state length,by simpa using width⟩, ?_,targets,?_,?_⟩
  · intro x hx
    have dst := graph.edge pc known x.1 (sends.enabled ▸ List.mem_map_of_mem hx)
    exact ⟨graph.bound x.1 dst, dst, sends.width ((promote_width ..).trans length) x hx⟩
  · intro keeps
    change retains c pc = true at keeps
    change score _ (store c rows pc got.live) pc < score _ rows pc
    rwa [score_store _ _ _ _ keeps hi]
  · intro j ne
    exact Nat.le_of_eq (score_other c rows pc got.live ne)

def total (code : Array Instr) := Worklist.weight (fun pc => (targets code pc).length) (List.range code.size)
def growth (code : Array Instr) := Worklist.weight (fun pc => (targets code pc).length - 1) (List.range code.size)

private theorem fanout (ins : Instr) : ins.successors.length ≤ 2 := by
  cases ins <;> simp [Instr.successors,Instr.edges]
  split <;> simp

theorem size_bounds (code : Array Instr) : total code ≤ code.size * 2 ∧ growth code ≤ code.size := by
  have a (i) (_ : i ∈ List.range code.size) : (targets code i).length ≤ 2 := by
    simpa [targets] using fanout code[i]!
  have b (i) (h : i ∈ List.range code.size) : (targets code i).length - 1 ≤ 1 := by
    have := a i h
    omega
  exact ⟨by simpa [total] using Worklist.weight_le _ _ a,by simpa [growth] using Worklist.weight_le _ _ b⟩

/-- The visit detecting a failure belongs to the history. The maximum
    pending length includes the current input. -/
def Measured (c : Config) (summary : Summary α) (entry : Live) (out : Result (Tables α)) :=
  ∃ history, Run (visit c summary) [initial c entry] (empty c.code.size) history out ∧
    history.length ≤ 1 + capacity c.slots.toList * total c.code ∧
    (∀ f ∈ history, f.rest.length + 1 ≤ 1 + capacity c.slots.toList * growth c.code) ∧
    Workspace c.code.size c.slots.size (retained c) (1 + capacity c.slots.toList * growth c.code) history out

private theorem unvisited (c : Config) (site : Nat → Prop) :
    (model (α := α) c site).state (empty c.code.size) := by
  refine ⟨⟨by simp [empty],?_⟩,by simp [empty]⟩
  simp [empty,Array.getElem?_replicate]

private theorem configured (c : Config) (summary : Summary α) (entry : Live)
    (size : entry.size = c.slots.size) (known : c.predecessors = predecessors c.code)
    (allow : ∀ pc op, c.possible pc op → op.canTakeFailure)
    (graph : Covered c site) :
    Measured c summary entry (Vive.Analysis.Worklist.run [initial c entry] (empty c.code.size) (visit c summary)) := by
  let g := model (α := α) c site
  have first : g.Ready (initial c entry) := ⟨graph.bound 0 graph.initial,graph.initial,size⟩
  have rows : g.state (empty c.code.size) := unvisited _ _
  have rank : ∀ i, g.keeps i → g.rank (empty c.code.size) i ≤ g.height := by
    intro i _
    simp [g,model,score,empty,Array.getElem?_replicate]
    split <;> simp
  have move := dispatch c summary allow graph
  obtain ⟨history,run,count,peak⟩ := Memoization.bounded (sparse c known site)
    (by simp [model,capacity]) move rfl first rows rank
  obtain ⟨seen,final⟩ := Memoization.states move rows (by simpa using first) run
  refine ⟨history,run,count,peak,?_,fun t result => Rows.space (final t result)⟩
  intro f here
  obtain ⟨table,pending⟩ := seen f here
  have space := Rows.space table
  exact ⟨space,space.cells (fun x h => (pending x h).2.2) (peak f here)⟩

variable (p : Program) (d : Proc) (code : Array Instr) (quiet : Std.HashSet String)
  (plan : CallFrame.Plan) (summary : Summary α) (materialize : Bool)

/-- Either entry construction returns the reader's diagnostic or the
    actual traversal produces its result with the stated bounds. -/
def Bounded (out : Result (Tables α)) :=
  match d.slots.toArray.mapM (Check.entrySlot d) with
  | .error e => out = Except.error e
  | .ok entry => Measured (setup p d code d.slots.toArray quiet plan materialize) summary entry out

def Accounted := Bounded p d code quiet plan summary materialize (walkStates p d code quiet plan summary materialize)

theorem walked (graph : Covered (setup p d code d.slots.toArray quiet plan materialize) site) :
    Accounted p d code quiet plan summary materialize := by
  unfold Accounted Bounded walkStates
  simp only [dispatch_eq]
  cases ok : d.slots.toArray.mapM (Check.entrySlot d) with
  | error e => simp only [ok,bind,Except.bind]
  | ok x =>
    simp only [ok,bind,Except.bind]
    apply configured _ _ _ _ rfl (fun _ _ h => setup_possible h) graph
    simpa [setup] using entry_width d ok

private theorem covered (nonempty : 0 < code.size)
    (targets : ∀ pc < code.size, ∀ k ∈ code[pc]!.successors, k < code.size) :
    Covered (setup p d code d.slots.toArray quiet plan materialize) (· < code.size) := by
  refine ⟨nonempty, fun _ h => h, ?_⟩
  intro i h j member
  exact targets i h j (List.mem_reverse.mp
    ((enabled_targets _ i _ (fun _ ok => setup_possible ok)).subset member))

/-- Static coverage suffices for either storage policy, without a
    typing derivation or assumptions about the visitor's result. -/
theorem resolved (nonempty : 0 < code.size)
    (targets : ∀ pc < code.size, ∀ k ∈ code[pc]!.successors, k < code.size) :
    Accounted p d code quiet plan summary materialize :=
  walked p d code quiet plan summary materialize (covered p d code quiet plan materialize nonempty targets)

section
variable {p d code quiet plan summary materialize}

/-- Every queued frame has an instruction and a full-width input.
    This includes the input on which the visit reports an error. -/
theorem pending_inputs (graph : ControlFlow.Graph code) (ok : d.slots.toArray.mapM (Check.entrySlot d) = .ok entry)
    (path : let c := setup p d code d.slots.toArray quiet plan materialize
      Run (visit c summary) [initial c entry] (empty code.size) history result) :
    ∀ f ∈ history, ∀ x ∈ f.input :: f.rest, x.1 < code.size ∧ x.2.live.size = d.slots.length := by
  let c := setup p d code d.slots.toArray quiet plan materialize
  let site := (· < code.size)
  let g := model (α := α) c site
  have all := covered p d code quiet plan materialize graph.entry (fun i hi => (graph.get i hi).successors)
  have move := dispatch c summary (fun _ _ h => setup_possible h) all
  have first : g.Ready (initial c entry) := ⟨graph.entry,graph.entry,entry_width d ok⟩
  have states := (Memoization.states move (unvisited c site) (by simpa using first) path).1
  intro f here x member
  have ready := (states f here).2 x member
  exact ⟨ready.1,ready.2.2⟩

theorem visited (graph : ControlFlow.Graph code) (ok : d.slots.toArray.mapM (Check.entrySlot d) = .ok entry)
    (path : let c := setup p d code d.slots.toArray quiet plan materialize
      Run (visit c summary) [initial c entry] (empty code.size) history result) :
    ∀ f ∈ history, f.input.1 < code.size :=
  fun f here => (pending_inputs graph ok path f here _ List.mem_cons_self).1

end

/-- The public reader projects its result from the tables produced
    by a bounded traversal. An error in entry construction or in a
    visited instruction also propagates through the projection. -/
def Projected (finish : Tables α → β) (result : Result β) :=
  ∃ out, Bounded p d code quiet plan summary materialize out ∧ out.map finish = result

def Reports := Projected p d code quiet plan (capture d.args.length code (conditions d))
  false (fun x => report d x.2) (Check.flow p d code quiet plan)

def Materializes := Projected p d code quiet plan (fun _ _ _ _ => ()) true Prod.fst
  (Check.flowStates p d code quiet plan)

private theorem project (graph : ControlFlow.Graph code) (finish : Tables α → β) :
    Projected p d code quiet plan summary materialize finish
      (do return finish (← walkStates p d code quiet plan summary materialize)) := by
  have h := resolved p d code quiet plan summary materialize graph.entry (fun i hi => (graph.get i hi).successors)
  refine ⟨_,h,?_⟩
  cases walkStates p d code quiet plan summary materialize <;> rfl

theorem flow (graph : ControlFlow.Graph code) : Reports p d code quiet plan :=
  project p d code quiet plan (capture d.args.length code (conditions d)) false graph (fun x => report d x.2)

theorem flowStates (graph : ControlFlow.Graph code) : Materializes p d code quiet plan :=
  project p d code quiet plan (fun _ _ _ _ => ()) true graph Prod.fst

end ViveProofs.Cost.Admission
