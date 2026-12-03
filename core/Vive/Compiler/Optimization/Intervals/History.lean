-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.Learn
import Vive.Core.Reference.Refusal

/-! A checked forward solution at every visited instruction. Calls
    retain facts only about slots preserved by the corresponding
    outcome. A determinate comparison contributes a single edge. -/
namespace Vive.Compiler.Optimization.Intervals
open Core Reference
open Flow (survives Valid)
open SSA.WordFacts (Known Matches)
variable {s t : Slots} {fs : Row} {plan : Thunk CallFrame.Plan} {q : CheckedProc}

def update (plan : Thunk CallFrame.Plan) (fs : Row) (op : Op) (ok : Bool) :=
  let new := learn fs op ok
  new.filter (·.2 != {}) ++ fs.filter fun p => survives plan op ok p.1 && !new.any (·.1 == p.1)

private theorem updated (h : Holds fs s) (new : Holds (learn fs op ok) t)
    (keep : ∀ i, survives plan op ok i → t[i]? = s[i]?) : Holds (update plan fs op ok) t := by
  unfold update
  refine Holds.append ?_ ?_
  · exact fun x h_ => new x (List.mem_filter.mp h_).1
  · exact preserved (keep := fun i => survives plan op ok i && !(learn fs op ok).any (·.1 == i))
      h (fun _ hi => keep _ (Bool.and_eq_true_iff.mp hi).1)

def predict (fs : Row) : Op → Option Bool
  | .cmp c a b => choose fs c a b
  | .set .. | .bin .. | .select .. => some true
  | _ => none

private theorem possible (h : Holds fs s) (raw : runOp policy s m op = .ok out) (hit : predict fs op = some b) :
    out.ok = b := by
  unfold predict at hit
  split at hit <;> try contradiction
  · obtain ⟨x,l,next⟩ := Result.bind_ok raw
    obtain ⟨y,r,done⟩ := Result.bind_ok next
    cases done
    exact h.choose hit l r
  all_goals cases hit; exact (runOp_outcome raw).resolve_right (by intro h; cases h)

private def widen (k : Known) : Known :=
  if k.low == k.high then k else {k with low := min k.low 1, high := SSA.WordFacts.largest}

private theorem wide (p : Matches k v) : Matches (widen k) v := by
  unfold widen
  split
  · exact p
  refine ⟨?_,(SSA.WordFacts.unknown v).upper,p.bits⟩
  change (min k.low 1).toNat ≤ v.toNat
  rw [SSA.WordFacts.min_nat]
  exact Nat.le_trans (Nat.min_le_left ..) p.lower

def arrive (pc target : Nat) (row : Row) :=
  if target ≤ pc then row.map fun p => (p.1,widen p.2) else row

private theorem arrived (h : Holds fs s) : Holds (arrive pc target fs) s := by
  unfold arrive
  split <;> try exact h
  intro p mem x read
  obtain ⟨q,old,rfl⟩ := List.mem_map.mp mem
  exact wide (h _ old _ read)

def advance (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) (fs : Row) : List (Nat × Row) :=
  let route := fun dest row => (dest,arrive pc dest row)
  match q.code[pc]? with
  | some (.jump j) => [route j fs]
  | some (.step op y n) =>
    let edge := fun ok => route (if ok then y else n) (update plan fs op ok)
    match predict fs op with
    | some ok => [edge ok]
    | none => [edge true,edge false]
  | _ => []

private theorem move (site : q.code[pc]? = some (.step op y n)) (step : Holds (update plan fs op ok) t)
    (go : j = if ok then y else n) (ok_ : ∀ b, predict fs op = some b → ok = b) :
    ∃ f, (j,f) ∈ advance plan q pc fs ∧ Holds f t := by
  refine ⟨arrive pc j (update plan fs op ok),?_,arrived step⟩
  cases same : predict fs op
  · cases ok <;> simp [advance,go,site,same]
  · simp [advance,go,site,same,ok_ _ same]

private theorem transition (valid : Holds fs s) (edge : CallFrame.Step plan.get q policy pc s j t) :
    ∃ f, (j,f) ∈ advance plan q pc fs ∧ Holds f t := by
  have other {op : Op} {ok y n} (site : q.code[pc]? = some (.step op y n))
      (go : j = if ok then y else n) (unk : predict fs op = none) (no : learn fs op ok = [])
      (keep : ∀ i, survives plan op ok i → t[i]? = s[i]?) :
      ∃ f, (j,f) ∈ advance plan q pc fs ∧ Holds f t :=
    move site (updated valid (no.symm ▸ empty t) keep) go (by simp [unk])
  cases edge with
  | jump site => exact ⟨arrive pc j fs,by simp [advance,site],arrived valid⟩
  | @op _ m op out y n site raw =>
    exact move site (updated valid (learned valid raw) (fun _ k => Flow.keeps raw k)) rfl (fun _ => possible valid raw)
  | @denied op _ _ y site may =>
    exact other site (ok := false) rfl (by cases may <;> rfl) (by cases may <;> rfl) (fun _ _ => rfl)
  | @scheduled op _ ok _ y n site obs =>
    exact other site (ok := ok) rfl (by cases obs <;> rfl) (by cases obs <;> rfl) (fun _ k => Flow.scheduled obs k)
  | call site ok same => exact other site (ok := ok) rfl rfl rfl same

abbrev Table := Array (Option Row)

def solve (plan : Thunk CallFrame.Plan) (q : CheckedProc) (initial : Row) : Option Table :=
  Analysis.forward q.code.size initial join (advance plan q)

/-- A missing solution carries an empty set of facts. In a checked
    solution, an absent row proves that its location is unreachable. -/
def atPC (solution : Option Table) (pc : Nat) : Option Row :=
  match solution with
  | none => some []
  | some table => table[pc]?.join

theorem merged (same : join old other == old) (h : Holds other s) : Holds old s := by
  rw [←beq_iff_eq.mp same]
  exact incoming h

theorem reached (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots) (given : Holds fs start) :
    ∃ row, atPC (solve plan q fs) pc = some row ∧ Holds row slots := by
  cases found : solve plan q fs
  · exact ⟨[],rfl,empty slots⟩
  · exact Analysis.closed_facts_on_visit (Analysis.forward_closed found) given merged
      (fun h step => transition h step.1) path

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) (params : Correspondence.Frame.Homes.Facts) :=
  solve plan q (seed params)

theorem onVisit (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) (initial : Correspondence.Frame.Homes.Holds params start) :
    Holds (Flow.row (infer plan q params) pc) slots := by
  obtain ⟨row,found,h⟩ := reached path (started initial)
  have lookup : Flow.row (infer plan q params) pc = (atPC (solve plan q (seed params)) pc).getD [] := by
    unfold infer; cases solve plan q (seed params) <;> rfl
  rwa [lookup,found]
end Vive.Compiler.Optimization.Intervals
