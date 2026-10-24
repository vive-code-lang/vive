import Colang.Resource

/-!
Forward responsibility checking with exact joins. A frontier keeps each
reachable pair of exit kind and complete slot shape. Different ownership
configurations stay correlated. The failure of any instruction on any
reachable shape rejects the entire frontier.
-/
namespace Colang.Flow

open Resource

abbrev Exit := ExitKind × Shape
abbrev Summary := Option (List Exit)

/-- Inserting whole states keeps cancellation distinct from normal completion. -/
private def distinct [BEq α] : List α → List α
  | [] => []
  | x :: xs => (distinct xs).insert x

private theorem distinct_all [BEq α] [LawfulBEq α] (xs : List α) (p : α → Bool) :
    (distinct xs).all p = xs.all p := by
  induction xs <;> simp [distinct, *]

private theorem distinct_nodup [BEq α] [LawfulBEq α] (xs : List α) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [distinct, List.insert]
    split
    · exact ih
    · apply List.nodup_cons.mpr
      rename_i absent
      exact ⟨fun member => absent (List.elem_eq_true_of_mem member), ih⟩

private def normal : Exit → Option Shape
  | (.normal, s) => some s
  | _ => none

private def pop : Exit → Option Exit
  | (_, []) => none
  | (k, none :: tail) => some (k, tail)
  | (k, some p :: tail) => (fallback p k).map (fun _ => (k, tail))

private def finish (inputs : List Shape) (branches : Summary) : Summary :=
  branches.map (fun reached => distinct (inputs.map (fun s => (.cancel, s)) ++ reached))

/-- Cancellation branches at each node. At a sequence boundary the second
    program is visited once with all distinct normally continuing shapes. -/
def forward (p : Program) (inputs : List Shape) : Summary :=
  let branches : Summary := match p with
  | .skip => some (inputs.map (fun s => (.normal, s)))
  | .fail => some (inputs.map (fun s => (.failure, s)))
  | .act op => inputs.mapM (fun s => (checkOp op s).map (fun t => (.normal, t)))
  | .branch l r => do return (← forward l inputs) ++ (← forward r inputs)
  | .scope initial body => do (← forward body (inputs.map (initial :: ·))).mapM pop
  | .seq a b => do
    let exits ← forward a inputs
    let finished := exits.filter (fun x => (normal x).isNone)
    (forward b (exits.filterMap normal)).map (finished ++ ·)
  finish inputs branches

private theorem finish_unique (inputs : List Shape) (s : Summary) {exits : List Exit}
    (found : finish inputs s = some exits) : exits.Nodup := by
  cases s with
  | none => cases found
  | some xs => cases found; exact distinct_nodup _

theorem frontier_unique (p : Program) (inputs : List Shape) (found : forward p inputs = some exits) :
    exits.Nodup := by
  rw [forward.eq_def] at found
  exact finish_unique _ _ found

def observe (summary : Summary) (post : Post) : Bool :=
  summary.any (fun exits => exits.all (fun x => post x.1 x.2))

private theorem all_and (xs : List α) (a b : α → Bool) :
    (xs.all a && xs.all b) = xs.all (fun x => a x && b x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [← ih, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

private theorem mapM_all (f : α → Option β) (xs : List α) (p : β → Bool) :
    (xs.mapM f).any (fun ys => ys.all p) = xs.all (fun x => (f x).any p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x <;> cases hs : xs.mapM f <;> simp_all [List.mapM_cons]

private theorem finish_observe (inputs : List Shape) (branches : Summary) (post : Post) :
    observe (finish inputs branches) post = (inputs.all (post .cancel) && observe branches post) := by
  cases branches <;> simp [finish, observe, distinct_all, Function.comp_def]

private theorem observe_pop (x : Exit) (post : Post) :
    (pop x).any (fun y => post y.1 y.2) = checkPop x.1 x.2 post := by
  obtain ⟨k, s⟩ := x
  cases s with
  | nil => rfl
  | cons head tail =>
    cases head with
    | none => rfl
    | some policy =>
      cases h : fallback policy k <;> simp [pop, checkPop, h]

private def continued (b : Program) (post : Post) (k : ExitKind) (s : Shape) : Bool :=
  match k with
  | .normal => check b s post
  | .failure => post .failure s
  | .cancel => post .cancel s

private theorem all_continued (exits : List Exit) (b : Program) (post : Post) :
    ((exits.filter (fun x => (normal x).isNone)).all (fun x => post x.1 x.2) &&
    (exits.filterMap normal).all (fun s => check b s post)) =
    exits.all (fun x => continued b post x.1 x.2) := by
  rw [List.all_filter, List.all_filterMap, all_and]
  congr 1
  funext x
  obtain ⟨k, s⟩ := x
  cases k <;> simp [normal, continued]

private theorem prepend_observe (exits : List Exit) (s : Summary) (post : Post) :
    observe (s.map (exits ++ ·)) post =
    (exits.all (fun x => post x.1 x.2) && observe s post) := by
  cases s <;> simp [observe]

/-- The result is exactly the continuation check for every input shape,
    including programs on which that checker rejects. -/
theorem forward_exact (p : Program) (inputs : List Shape) (post : Post) :
    observe (forward p inputs) post = inputs.all (fun s => check p s post) := by
  induction p generalizing inputs post with
  | skip =>
    change observe (finish inputs _) _ = _
    rw [finish_observe]
    simp [observe, Function.comp_def, all_and, check]
  | fail =>
    change observe (finish inputs _) _ = _
    rw [finish_observe]
    simp [observe, Function.comp_def, all_and, check]
  | act op =>
    change observe (finish inputs _) _ = _
    rw [finish_observe]
    simp only [observe, mapM_all, all_and, check]
    congr 1
    funext s
    cases hx : checkOp op s <;> rfl
  | branch l r il ir =>
    change observe (finish inputs _) _ = _
    rw [finish_observe]
    have split : observe (do return (← forward l inputs) ++ (← forward r inputs)) post =
        (observe (forward l inputs) post && observe (forward r inputs) post) := by
      cases hl : forward l inputs <;> cases hr : forward r inputs <;> simp [observe]
    rw [split, il, ir, all_and, all_and]
    rfl
  | scope initial body ih =>
    change observe (finish inputs _) _ = _
    rw [finish_observe]
    have popAll : observe (do (← forward body (inputs.map (initial :: ·))).mapM pop) post =
        observe (forward body (inputs.map (initial :: ·))) (fun k t => checkPop k t post) := by
      cases hx : forward body (inputs.map (initial :: ·)) <;>
        simp [observe, mapM_all, observe_pop]
    rw [popAll, ih, List.all_map, all_and]
    rfl
  | seq a b ia ib =>
    change observe (finish inputs _) _ = _
    rw [finish_observe]
    have chain : observe (do
          let exits ← forward a inputs
          let stopped := exits.filter (fun x => (normal x).isNone)
          (forward b (exits.filterMap normal)).map (stopped ++ ·)) post =
        observe (forward a inputs) (continued b post) := by
      cases ha : forward a inputs with
      | none => rfl
      | some exits =>
        change observe ((forward b (exits.filterMap normal)).map
          ((exits.filter (fun x => (normal x).isNone)) ++ ·)) post =
          exits.all (fun x => continued b post x.1 x.2)
        rw [prepend_observe, ib, all_continued]
    rw [chain, ia, all_and]
    rfl

def accepts (p : Program) : Bool := observe (forward p [[]]) (fun _ s => s.isEmpty)

theorem accepts_eq (p : Program) : accepts p = Resource.accepts p := by
  simp [accepts, Resource.accepts, forward_exact]

namespace Examples

def live : Shape := [some .auto, some .auto]
private def step : Program := .branch (.act (.use 0)) (.act (.use 1))

/-- Each branch reads a different live resource. Both paths reach the same join. -/
def reads : Nat → Program
  | 0 => .skip
  | n + 1 => .seq step (reads n)

/-- Before joining, count normal completions by following the same per-path
    continuations as the CPS checker. This is its number of normal post calls
    when every branch and post succeeds. A rejecting check can short-circuit. -/
def normalPostCalls (p : Program) (s : Shape) (post : Shape → Nat) : Nat := match p with
  | .skip => post s
  | .fail => 0
  | .act op => ((checkOp op s).map post).getD 0
  | .branch l r => normalPostCalls l s post + normalPostCalls r s post
  | .seq a b => normalPostCalls a s (fun t => normalPostCalls b t post)
  | .scope init body => normalPostCalls body (init :: s) fun t =>
    ((pop (.normal, t)).map (fun e => post e.2)).getD 0

theorem reads_old_calls (n : Nat) (post : Shape → Nat) :
    normalPostCalls (reads n) live post = 2^n * post live := by
  induction n with
  | zero => simp [reads, normalPostCalls]
  | succ n ih =>
    change normalPostCalls (reads n) live post + normalPostCalls (reads n) live post = _
    rw [ih, Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc, Nat.two_mul]

/-- Exactly two exit kinds survive every join, with one shape as the input to
    the next read. This remains true for arbitrarily many successive branches. -/
theorem reads_frontier (n : Nat) :
    forward (reads n) [live] = some [(.cancel, live), (.normal, live)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finish [live] ((forward (reads n) [live]).map ([(ExitKind.cancel, live)] ++ ·)) = _
    rw [ih]
    rfl

theorem scoped_reads_accepts (n : Nat) :
    accepts (.scope (some .auto) (.scope (some .auto) (reads n))) = true := by
  change observe (finish [[]] ((finish [[some .auto]]
      ((forward (reads n) [live]).bind (·.mapM pop))).bind (·.mapM pop))) _ = true
  rw [reads_frontier]
  rfl

/-- Moving and retaining are feasible outcomes, each with exactly one owner.
    A post that assumes the source slot is always occupied must reject. -/
private def maybeMove : Program := .branch (.act (.move 1 0)) .skip
private def source : Shape := [none, some .auto]
private def destination : Shape := [some .auto, none]

example : observe (forward maybeMove [source])
    (fun _ s => s == source || s == destination) = true := rfl
example : observe (forward maybeMove [source]) (fun _ s => s == source) = false := rfl
example : observe (forward (.branch .fail .skip) [[]])
    (fun k _ => k != .failure) = false := rfl

end Examples

end Colang.Flow
