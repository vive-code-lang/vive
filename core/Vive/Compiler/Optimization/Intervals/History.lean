-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.Learn
import Vive.Core.Reference.Refusal
import Vive.Core.StoredWord.Scalar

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
  | .divmod _ _ _ d => choose fs .lt (.lit 0) d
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
  · obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨y,r,done⟩ := Result.bind_ok next
    have positive := h.choose (u := 0) hit rfl r
    split at done <;> cases done <;> simp_all [IR.Cmp.eval,UInt64.pos_iff_ne_zero]
  all_goals cases hit; exact (runOp_outcome raw).resolve_right (by intro h; cases h)

def advance (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) (fs : Row) : List (Nat × Row) :=
  match q.code[pc]? with
  | some (.jump j) => [(j,fs)]
  | some (.step op y n) =>
    let edge := fun ok => ((if ok then y else n),update plan fs op ok)
    match predict fs op with
    | some ok => [edge ok]
    | none => [edge true,edge false]
  | _ => []

private theorem move (site : q.code[pc]? = some (.step op y n)) (step : Holds (update plan fs op ok) t)
    (go : j = if ok then y else n) (ok_ : ∀ b, predict fs op = some b → ok = b) :
    ∃ f, (j,f) ∈ advance plan q pc fs ∧ Holds f t := by
  refine ⟨_,?_,step⟩
  cases same : predict fs op
  · cases ok <;> simp [advance,go,site,same]
  · simp [advance,go,site,same,ok_ _ same]

theorem transition (valid : Holds fs s) (edge : CallFrame.Step plan.get q policy pc s j t) :
    ∃ f, (j,f) ∈ advance plan q pc fs ∧ Holds f t := by
  have other {op : Op} {ok y n} (site : q.code[pc]? = some (.step op y n))
      (go : j = if ok then y else n) (unk : predict fs op = none) (no : learn fs op ok = [])
      (keep : ∀ i, survives plan op ok i → t[i]? = s[i]?) :
      ∃ f, (j,f) ∈ advance plan q pc fs ∧ Holds f t :=
    move site (updated valid (no.symm ▸ empty t) keep) go (by simp [unk])
  cases edge with
  | jump site => exact ⟨_,by simp [advance,site],valid⟩
  | @op _ m op out y n site raw =>
    exact move site (updated valid (learned valid raw) (fun _ k => Flow.keeps raw k)) rfl (fun _ => possible valid raw)
  | @denied op _ _ y site may =>
    exact other site (ok := false) rfl (by cases may <;> rfl) (by cases may <;> rfl) (fun _ _ => rfl)
  | @scheduled op _ ok _ y n site obs =>
    exact other site (ok := ok) rfl (by cases obs <;> rfl) (by cases obs <;> rfl) (fun _ k => Flow.scheduled obs k)
  | call site ok same => exact other site (ok := ok) rfl rfl rfl same

abbrev Table := Array (Option Row)

/-- On a backedge, move a growing bound to the next range supported
    by the store analysis. Keep bounds that already cover the edge. -/
private def broaden (old new : Known) : Known :=
  let combined := old.join new
  let low := if new.low < old.low then min new.low 1 else old.low
  let high := if old.high < new.high then StoredWord.ceiling (StoredWord.loopBound new.high.toNat) else old.high
  {combined with low,high}

def merge (pc dst : Nat) (old new : Row) : Row :=
  if pc < dst then join old new else
  old.filterMap fun p => (new.find? (·.1 == p.1)).map fun q => (p.1,broaden p.2 q.2)

/-- Validate the widened solution against the original transfer. -/
def propagate (size : Nat) (initial : Row) (transfer : Nat → Row → List (Nat × Row)) : Option Table :=
  (Analysis.iterate size initial merge transfer).2.filter (Analysis.closed initial join transfer)

theorem closed (ran : propagate size initial transfer = some table) : Analysis.closed initial join transfer table :=
  (Option.filter_eq_some.mp ran).2

def solve (plan : Thunk CallFrame.Plan) (q : CheckedProc) (initial : Row) : Option Table :=
  propagate q.code.size initial (advance plan q)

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
  · exact Analysis.closed_facts_on_visit (closed found) given merged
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
