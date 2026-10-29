import Vive.Values.Parallel
import Vive.Values.RangeReference
import Vive.Values.Reference.Machine

/-! A checked join gives the two workers independent caller slots. -/
namespace Vive.Values.Reference.ParallelReturn

private abbrev writes (slots : Slots) (updates : List (Nat × Option Value)) : Slots :=
  updates.foldl (fun state update => state.set! update.1 update.2) slots

/-- The two real frame operations clear the captured slots and install the worker's return values. -/
private abbrev updates (args : List Nat) (returned : Slots) : List (Nat × Option Value) :=
  args.map (fun i => (i, none)) ++ args.zipIdx.map (fun (i, j) => (i, returned[j]!))

private theorem writes_return (slots returned : Slots) (args : List Nat) :
    writes slots (updates args returned) = restoreArgs (moveArgs slots args) args returned := by
  simp [writes, updates, restoreArgs, moveArgs, List.foldl_append, List.foldl_map]

private theorem update_origin (p : Nat × Option Value) (member : p ∈ updates args returned) : p.1 ∈ args := by
  rcases List.mem_append.mp member with clear | install
  · obtain ⟨i, inArgs, rfl⟩ := List.mem_map.mp clear
    exact inArgs
  · obtain ⟨⟨i,j⟩, inArgs, rfl⟩ := List.mem_map.mp install
    exact List.fst_mem_of_mem_zipIdx inArgs

private theorem writes_one (slots : Slots) (others : List (Nat × Option Value))
    (i : Nat) (v : Option Value) (apart : ∀ p ∈ others, i ≠ p.1) :
    writes (slots.set! i v) others = (writes slots others).set! i v := by
  induction others generalizing slots with
  | nil => rfl
  | cons p rest ih =>
    change writes ((slots.set! i v).set! p.1 p.2) rest = (writes (slots.set! p.1 p.2) rest).set! i v
    have commute : (slots.set! i v).set! p.1 p.2 = (slots.set! p.1 p.2).set! i v := by
      simpa [Array.set!_eq_setIfInBounds] using Array.setIfInBounds_comm (xs := slots) v p.2 (apart p (by simp))
    rw [commute]
    exact ih _ (fun q h => apart q (List.mem_cons_of_mem _ h))

private theorem writes_commute (slots : Slots) (left right : List (Nat × Option Value))
    (apart : ∀ p ∈ left, ∀ q ∈ right, p.1 ≠ q.1) :
    writes (writes slots left) right = writes (writes slots right) left := by
  induction left generalizing slots with
  | nil => rfl
  | cons p rest ih =>
    change writes (writes (slots.set! p.1 p.2) rest) right = writes ((writes slots right).set! p.1 p.2) rest
    rw [ih _ (fun q h => apart q (List.mem_cons_of_mem _ h)), writes_one _ _ _ _ (apart p (by simp))]

/-- A whole-argument call records no parent views. On either ordinary worker exit,
    the machine applies these exact moves and return writes and selects the matching continuation. -/
theorem worker_machine_return (program : Checked) (policy : RunPolicy) (caller worker : Machine.Frame)
    (arm : Parallel.Arm) (rest : List Machine.Continuation) (mem : Memory) (yes no : Nat)
    (returned : worker.proc.code[worker.pc]? = some (.ret ok)) :
    let saved : Machine.Continuation := ⟨{caller with slots := moveArgs caller.slots arm.slots}, arm.slots, [], yes, no⟩
    let slots := restoreArgs (moveArgs caller.slots arm.slots) arm.slots worker.slots
    Machine.advance program policy worker (saved :: rest) mem =
      .ok (.next {caller with pc := if ok then yes else no, slots} rest mem) := by
  simp [Machine.advance, returned, restoreParents, pure, Except.pure]

/-- The caller slots are independent of the order in which a checked site's workers
    publish their results. Either may replace or consume any of its own captures. -/
theorem worker_returns_commute (site : Parallel.Site) (caller left right : Slots) :
    let finish := fun s args out => restoreArgs (moveArgs s args) args out
    finish (finish caller site.left.slots left) site.right.slots right =
      finish (finish caller site.right.slots right) site.left.slots left := by
  dsimp only
  simp only [← writes_return]
  apply writes_commute
  intro p hp q hq
  exact (List.pairwise_append.mp site.separate).2.2 _ (update_origin p hp) _ (update_origin q hq)

/-- Returning on either ordinary edge leaves the sibling's complete captures intact. -/
theorem sibling_captures (site : Parallel.Site) (caller left right : Slots) :
    (∀ i ∈ site.right.slots, (restoreArgs (moveArgs caller site.left.slots) site.left.slots left)[i]? = caller[i]?) ∧
    (∀ i ∈ site.left.slots, (restoreArgs (moveArgs caller site.right.slots) site.right.slots right)[i]? = caller[i]?) := by
  have apart := (List.pairwise_append.mp site.separate).2.2
  constructor
  · intro i member
    exact Range.call_other _ _ _ _ (fun other => apart i other i member rfl)
  · intro i member
    exact Range.call_other _ _ _ _ (fun other => apart i member i other rfl)

/-- Dispatch refusal reaches the unstarted edge with the same caller, stack and memory. -/
theorem unstarted (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory)
    (site : f.proc.code[f.pc]? = some (.step .joinStart yes no)) (denied : policy.admitParallel = false) :
    Machine.advance program policy f stack mem = .ok (.next {f with pc := no} stack mem) := by
  simp [Machine.advance, site, runOp, denied, bind, Except.bind, pure, Except.pure]

end Vive.Values.Reference.ParallelReturn
