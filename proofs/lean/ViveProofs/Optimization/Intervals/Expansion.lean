-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Intervals.Certified

namespace ViveProofs.Optimization.Intervals
open Vive.Core Reference
open Vive.Compiler.Optimization.Intervals

open Vive.Analysis (closed_facts_on_visit)
open Vive.Compiler.Optimization.Flow (validated retention)

variable {g : Checked} {q : CheckedProc} {plan : Thunk CallFrame.Plan} {read : Solver}

private theorem base (h : CallFrame.validates g plan.get) : Accurate g (solve plan) :=
  fun ran fs => reached (CallFrame.suppliedSizedVisit h ran) fs

/-- Retain a single lazy child analysis at each direct call. Both
exits, loop revisits and the final check share its table. -/
def summaries (g : Checked) (plan : Thunk CallFrame.Plan) (read : Solver) (q : CheckedProc) (fs : Row) :=
  let local_ := Thunk.mk fun _ => solve plan q fs
  Array.ofFn (fun i : Fin q.code.size =>
    capture g read q i (Thunk.mk fun _ => (atPC local_.get i).getD []))

abbrev Tables := Array (Option Summary)

def move (plan : Thunk CallFrame.Plan) (q : CheckedProc) (results : Tables) (pc : Nat) (fs : Row) :=
  let next := advance plan q pc fs
  match results[pc]?.join with
  | none => next
  | some out => next.map fun (dst,more) => (dst,effects (some out) dst ++ more)

private def Given (plan : Thunk CallFrame.Plan) (q : CheckedProc) (results : Tables) (policy : RunPolicy)
    (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  CallFrame.Step plan.get q policy pc s dst t ∧ Holds (effects results[pc]?.join dst) t

private theorem required (path : Vive.Analysis.Visit (Hop g plan read policy q) start pc s) (prev : Holds fs start) :
    ∃ row, atPC (solve plan q fs) pc = some row ∧ Holds row s := by
  cases got : solve plan q fs
  · exact ⟨[],rfl,empty _⟩
  · exact closed_facts_on_visit (closed got) prev merged (fun a b => transition a b.1) path

private theorem used (path : Vive.Analysis.Visit (Hop g plan read policy q) start pc s) (prev : Holds fs start) :
    Vive.Analysis.Visit (Given plan q (summaries g plan read q fs) policy) start pc s := by
  induction path with
  | entry => exact .entry
  | @next pc before dst s xs action ih =>
    refine ih.next ⟨action.1,?_⟩
    unfold summaries
    rw [Array.getElem?_ofFn]
    split
    · obtain ⟨row,at_,valid⟩ := required xs prev
      let seed := Thunk.mk fun _ => (atPC (solve plan q fs) pc).getD []
      have ok : Holds seed.get before := by simpa [seed,at_] using valid
      exact action.2 seed ok
    · exact empty _

private theorem continue_ (prev : Holds fs s) (h : Given plan q results policy pc s dst t) :
    ∃ facts, (dst,facts) ∈ move plan q results pc fs ∧ Holds facts t := by
  obtain ⟨old,inside,ok⟩ := transition prev h.1
  unfold move
  cases hit : results[pc]?.join with
  | none => exact ⟨_,inside,ok⟩
  | some summary =>
    have given := h.2
    rw [hit] at given
    exact ⟨_,List.mem_map.mpr ⟨(dst,old),inside,rfl⟩,given.append ok⟩

def extend (g : Checked) (plan : Thunk CallFrame.Plan) (read : Solver) (q : CheckedProc) (fs : Row) :=
  propagate q.code.size fs (move plan q (summaries g plan read q fs))

theorem expand (valid : CallFrame.validates g plan.get) (inner : Accurate g read) : Accurate g (extend g plan read) := by
  intro q pc fs a s policy grant path prev
  cases hit : extend g plan read q fs
  · exact ⟨[],rfl,empty _⟩
  · exact closed_facts_on_visit (closed hit) prev merged continue_ (used (visit valid inner path) prev)

private theorem smaller {names : List String} (hit : (x : String) ∈ names) : (names.erase x).length < names.length := by
  rw [List.length_erase_of_mem hit]
  exact Nat.sub_lt (List.length_pos_of_mem hit) (by decide)

/-- The optimizer's constant evaluator recurses into helpers with
word slots. Summarize each such child under its caller's intervals.
Repeated names and other workers use their ordinary local analysis. -/
def helper (g : Checked) (plan : Thunk CallFrame.Plan) (names : List String) (q : CheckedProc) (fs : Row) : Option Table :=
  if _ok : q.decl.slots.all (·.ty == .word) ∧ q.decl.name ∈ names then
    extend g plan (fun child row => helper g plan (names.erase q.decl.name) child row) q fs
  else solve plan q fs
termination_by names.length
decreasing_by exact smaller _ok.2

theorem helpers (h : CallFrame.validates g plan.get) (names : List String) : Accurate g (helper g plan names) := by
  intro q pc fs a s policy grant path prev
  rw [helper]
  split
  · exact expand h (helpers h (names.erase q.decl.name)) path prev
  · exact base h path prev
termination_by names.length
decreasing_by apply smaller; exact And.right ‹_ ∧ _›

def across (g : Checked) : Solver :=
  let plan := Thunk.mk fun _ => retention g
  extend g plan (helper g plan (g.procs.map (·.decl.name)))

theorem across_sound (g : Checked) : Accurate g (across g) := by
  apply expand
  · exact validated
  · exact helpers validated _

end ViveProofs.Optimization.Intervals
