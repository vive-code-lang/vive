-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution
import Vive.Analysis.Flow
import Vive.Compiler.Optimization.Arguments

/-! A bit of information per physical bank suffices to identify
an empty restore. An unsuccessful restore clears that bank's mark
on its distinct refusal edge. Cleanup can retain passed inputs. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference
abbrev Mask := List Nat

/-- A candidate set of workers and positions that may carry saved
words across method boundaries. Forks require a common clock. -/
structure Methods where
  signatures : List (String × Nat) := []
  mark : String → Mask := fun _ => []
  fixed : Bool := false
  worker : String → Worker := Worker.ordinary
  mayReturn : String → Bool → Bool := fun _ _ => true

abbrev Methods.bound (m : Methods) (q : CheckedProc) := m.mark q.decl.name

def swappedMarks (full : Mask) (src dst : Nat) :=
  if src ∈ full ∨ dst ∈ full then src :: dst :: full else full

def dirty (env : Methods) (q : CheckedProc) (old : Mask) (op : Instr) (dest : Nat) : Mask :=
  match op with
  | .step (.bank (.save k _)) .. => k :: old
  | .step (.bank (.restore _ k)) y _ => if dest = y then old else old.filter (· != k)
  | .step (.bank .cleanup) .. => old.filter (ValueInputs.retained q.decl)
  | .step (.call ..) .. => env.bound q ++ old
  | .step (.move s d) .. => swappedMarks old s d
  | _ => old

/-- Gates start both workers or take the unstarted edge. The two
calls after a gate describe its arms and their continuations. -/
def directRoute (env : Methods) : Instr → Bool
  | .step .joinStart .. | .step (.call ..) .. => !env.fixed
  | _ => true

theorem allDirect (plain : env.fixed = false) : directRoute env ins := by unfold directRoute; split <;> simp [plain]

private def statuses (env : Methods) (name : String) := [true,false].filter (env.mayReturn name)

private theorem belongs (given : env.mayReturn name v) : v ∈ statuses env name :=
  List.mem_filter.mpr ⟨by cases v <;> simp,given⟩

def landings (env : Methods) (f : Parallel.Site) :=
  (statuses env f.left.name).flatMap fun l => (statuses env f.right.name).map (f.continuation l)

private theorem lands (lhs : env.mayReturn f.left.name l) (rhs : env.mayReturn f.right.name r) :
    f.continuation l r ∈ landings env f := by
  exact List.mem_flatMap.mpr ⟨l,belongs lhs,List.mem_map.mpr ⟨r,belongs rhs,rfl⟩⟩

def steps (env : Methods) (q : CheckedProc) (pc : Nat) (i : Instr) : List (Nat × Bool) :=
  if directRoute env i then i.successors.map (·,false) else
    match i with
    | .step .joinStart _ n =>
      let declined := if q.decl.body[pc]!.totalFork then [] else [(n,false)]
      let called := (Parallel.site q pc).toOption.toList.flatMap (landings env)
      declined ++ called.map (·,true)
    | .step (.call name ..) y n =>
      (statuses env name).map fun ok => (if ok then y else n,false)
    | _ => []

def marks (env : Methods) (q : CheckedProc) (full : Mask) (i : Instr) (j : Nat) (joined : Bool) :=
  if joined then env.bound q ++ (env.bound q ++ full) else dirty env q full i j

inductive Route (env : Methods) (q : CheckedProc) : Nat → Mask → Nat → Mask → Prop where
  | go (site : q.code[pc]? = some i) (edge : (j,both) ∈ steps env q pc i) : Route env q pc old j (marks env q old i j both)

abbrev Visits (env : Methods) (q : CheckedProc) (pc : Nat) (full : Mask) := Analysis.Visit (Route env q) (env.bound q) pc full

theorem Visits.entry : Visits env q 0 (env.bound q) := Analysis.Visit.entry

theorem Visits.next (seen : Visits env q pc full) (site : q.code[pc]? = some i) (edge : j ∈ i.successors)
    (local_ : directRoute env i := by rfl) : Visits env q j (dirty env q full i j) := by
  apply Analysis.Visit.next seen (.go (both := false) site ?_)
  unfold steps
  rw [if_pos local_]
  exact List.mem_map.mpr ⟨_,edge,rfl⟩

theorem Visits.resumed (seen : Visits env q pc full)
    (site : q.code[pc]? = some (.step (.call name types args []) y n)) (allow : env.mayReturn name ok) :
    Visits env q (if ok then y else n) (env.bound q ++ full) := by
  cases fixed : env.fixed
  · exact seen.next site (by cases ok <;> first | exact .head _ | exact .tail _ (.head _)) (allDirect fixed)
  · apply Analysis.Visit.next seen (.go (both := false) site ?_)
    simp only [steps,directRoute,fixed,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    exact List.mem_map.mpr ⟨_,belongs allow,rfl⟩

theorem Visits.denied (seen : Visits env q pc full) (gate : q.code[pc]? = some (.step .joinStart y n))
    (fixed : env.fixed = true) (canFail : q.decl.body[pc]!.totalFork = false) : Visits env q n full := by
  apply Analysis.Visit.next seen (.go (both := false) gate ?_)
  simp only [steps,directRoute,fixed,canFail,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact .head _

theorem Visits.joined (seen : Visits env q pc full) (gate : q.code[pc]? = some (.step .joinStart y n))
    (site : Parallel.site q pc = .ok f) (fixed : env.fixed = true)
    (l : env.mayReturn f.left.name x) (r : env.mayReturn f.right.name z) :
    Visits env q (f.continuation x z) (env.bound q ++ (env.bound q ++ full)) := by
  apply Analysis.Visit.next seen (.go (both := true) gate ?_)
  simp only [steps,directRoute,fixed,Bool.not_true,Bool.false_eq_true,↓reduceIte,site,Except.toOption,Option.toList,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨_,lands l r,rfl⟩

def transfer (env : Methods) (q : CheckedProc) (pc : Nat) (full : Mask) :=
  match q.code[pc]? with
  | some i => (steps env q pc i).map (fun (j,both) => (j,marks env q full i j both))
  | none => []

def solve (env : Methods) (q : CheckedProc) := Analysis.forward q.code.size (env.bound q) Flow.joinSlots (transfer env q)

abbrev Covers (full held : Mask) := ∀ i ∈ held, i ∈ full

private theorem union_covers (same : Flow.joinSlots old out == old) (prior : Covers out mask) : Covers old mask := by
  intro i hit
  have seen := prior i hit
  rw [←beq_iff_eq.mp same]
  by_cases known : i ∈ old <;> simp [Flow.joinSlots,seen,known]

private theorem filtered {keep : Nat → Bool} (h : Covers full held) : Covers (full.filter keep) (held.filter keep) := by
  intro i hit
  exact List.mem_filter.mpr ⟨h _ (List.mem_filter.mp hit).1,(List.mem_filter.mp hit).2⟩

private theorem after (h : Covers full held) : Covers (dirty env q full i j) (dirty env q held i j) := by
  unfold dirty
  split
  · intro idx member
    exact List.mem_cons.mpr ((List.mem_cons.mp member).imp_right (h idx))
  · split <;> first | exact h | exact filtered h
  · exact filtered h
  · intro i member
    exact List.mem_append.mpr ((List.mem_append.mp member).imp_right (h i))
  · unfold swappedMarks
    split <;> split
    · intro i member
      simp only [List.mem_cons] at member ⊢
      exact member.imp_right (Or.imp_right (h i))
    · exact fun i member => .tail _ (.tail _ (h i member))
    · rename_i empty touched
      exact (empty (touched.imp (h _) (h _))).elim
    · exact h
  · exact h

private theorem marked (h : Covers full held) : Covers (marks env q full i j both) (marks env q held i j both) := by
  cases both
  · exact after h
  · unfold marks
    intro k hit
    simp only [↓reduceIte,List.mem_append] at hit ⊢
    exact hit.imp_right (Or.imp_right (h k))

theorem Visits.facts (seen : Visits env q pc held) (ran : solve env q = some table) :
    ∃ full, (table[pc]?).join = some full ∧ Covers full held := by
  apply Analysis.facts_on_visit (meaning := Covers) ran (by intro _ h; exact h) union_covers _ seen
  intro _ full _ j _ h one
  cases one with
  | go site edge =>
    exact ⟨_,by simp only [transfer,site]; exact List.mem_map.mpr ⟨_,edge,rfl⟩,marked h⟩

end Vive.Compiler.Optimization.Banks
