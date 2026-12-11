import Vive.Core.Parallel.Site
import Vive.Core.Range.Restoration
import Vive.Core.Reference.Machine

/-! A checked join gives the two workers independent caller slots. -/
namespace Vive.Core.Reference.ParallelReturn

private theorem whole_call_of_read (ins : Option Instr) (message : String)
    (read : (do
      let some (.step (.call n ts xs []) y f) := ins | throw message
      return (n, ts, xs, y, f) : Result _) = .ok (name, types, slots, yes, no)) :
    ins = some (.step (.call name types slots []) yes no) := by
  split at read
  next => cases read; rfl
  next => contradiction

/-- Every accepted fork names one whole-argument left call and the same right call
    on both left outcomes. The successors come directly from the checked procedure. -/
theorem site_calls (q : CheckedProc) (pc : Nat) (s : Parallel.Site) (admitted : Parallel.site q pc = .ok s) :
    s.gate = pc ∧ q.code[pc]? = some (.step .joinStart s.leftPC s.unstarted) ∧
    (∃ types, q.code[s.leftPC]? = some (.step (.call s.left.name types s.left.slots []) s.rightYes s.rightNo)) ∧
    (∃ types, q.code[s.rightYes]? = some (.step (.call s.right.name types s.right.slots []) s.both s.leftOnly) ∧
      q.code[s.rightNo]? = some (.step (.call s.right.name types s.right.slots []) s.rightOnly s.neither)) := by
  unfold Parallel.site at admitted
  split at admitted
  next _ leftPC unstarted gate =>
    obtain ⟨⟨left, lt, xs, ry, rn⟩, leftCall, fromLeft⟩ := Result.bind_ok admitted
    obtain ⟨⟨right, ts, ys, both, leftOnly⟩, rightYes, fromRight⟩ := Result.bind_ok fromLeft
    obtain ⟨⟨again, us, zs, rightOnly, neither⟩, rightNo, accepted⟩ := Result.bind_ok fromRight
    simp only [bind, Except.bind, pure, Except.pure] at accepted
    split at accepted <;> rename_i equal <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at equal
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := equal
    repeat (split at accepted <;> try contradiction)
    cases accepted
    exact ⟨rfl, gate, ⟨lt, whole_call_of_read (q.code[leftPC]?) _ leftCall⟩,
      ⟨ts, whole_call_of_read (q.code[ry]?) _ rightYes, whole_call_of_read (q.code[rn]?) _ rightNo⟩⟩
  next => contradiction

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

/-- Entering a resolved ordinary worker creates the continuation that restores its
    result on either exit. The worker may change memory before it returns. -/
def WorkerFrame (program : Checked) (policy : RunPolicy) (caller : Machine.Frame)
    (arm : Parallel.Arm) (yes no : Nat) : Prop :=
  ∀ (callee : CheckedProc), Machine.findProc program arm.name = .ok callee →
    callee.decl.nativeLeaf.isSome = false →
    ∀ (stack : List Machine.Continuation) (mem : Memory), ∃ saved,
      Machine.advance program policy caller stack mem =
        .ok (.next (Machine.frame callee ((arm.slots.map fun i => caller.slots[i]!).toArray)) (saved :: stack) mem) ∧
      ∀ (worker : Machine.Frame) (current : Memory) (ok : Bool), worker.proc.code[worker.pc]? = some (.ret ok) →
        Machine.advance program policy worker (saved :: stack) current =
          .ok (.next { caller with
            pc := if ok then yes else no
            slots := restoreArgs (moveArgs caller.slots arm.slots) arm.slots worker.slots } stack current)

private theorem whole_worker_frame (caller : Machine.Frame)
    (call : caller.proc.code[caller.pc]? = some (.step (.call arm.name types arm.slots []) yes no)) :
    WorkerFrame program policy caller arm yes no := by
  intro callee resolved ordinary stack mem
  refine ⟨⟨{caller with slots := moveArgs caller.slots arm.slots}, arm.slots, [], yes, no⟩, ?_, ?_⟩
  · simp [Machine.advance, call, prepare_empty, resolved, ordinary, bind, Except.bind, pure, Except.pure]
  · intro worker current ok returned
    exact worker_machine_return program policy caller worker arm stack current yes no returned

/-- The checked site itself supplies all three source calls. Each actual call creates
    its saved frame, including the right worker after either outcome from the left. -/
theorem site_worker_frames (caller : Machine.Frame) (admitted : Parallel.site caller.proc gate = .ok site) :
    WorkerFrame program policy {caller with pc := site.leftPC} site.left site.rightYes site.rightNo ∧
    WorkerFrame program policy {caller with pc := site.rightYes} site.right site.both site.leftOnly ∧
    WorkerFrame program policy {caller with pc := site.rightNo} site.right site.rightOnly site.neither := by
  obtain ⟨_, _, ⟨_, left⟩, ⟨_, rightYes, rightNo⟩⟩ := site_calls _ _ _ admitted
  exact ⟨whole_worker_frame _ left, whole_worker_frame _ rightYes, whole_worker_frame _ rightNo⟩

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

/-- Clearing both captures before launch and restoring them after the
    join gives the same slots as two consecutive whole-frame calls. -/
theorem joined_slots (site : Parallel.Site) (caller left right : Slots) :
    let l := site.left.slots
    let r := site.right.slots
    restoreArgs (restoreArgs (moveArgs caller (l ++ r)) l left) r right =
      restoreArgs (moveArgs (restoreArgs (moveArgs caller l) l left) r) r right := by
  let save := site.right.slots.map (fun i => (i, (none : Option Value)))
  let put := site.left.slots.zipIdx.map (fun (i,j) => (i,left[j]!))
  have apart : ∀ x ∈ save, ∀ y ∈ put, x.1 ≠ y.1 := by
    intro x hx y hy
    have r := update_origin (returned := right) x (List.mem_append.mpr (.inl hx))
    have l := update_origin (returned := left) y (List.mem_append.mpr (.inr hy))
    exact Ne.symm ((List.pairwise_append.mp site.separate).2.2 _ l _ r)
  have same := writes_commute (moveArgs caller site.left.slots) save put apart
  dsimp only
  apply congrArg (fun s => restoreArgs s site.right.slots right)
  simpa [writes,save,put,moveArgs,restoreArgs,List.foldl_append,List.foldl_map] using same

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

/-- Admission identifies the actual dispatch instruction, including both the
    first worker and the untouched caller's unstarted continuation. -/
theorem site_dispatch (program : Checked) (policy : RunPolicy) (caller : Machine.Frame)
    (admitted : Parallel.site caller.proc caller.pc = .ok site) (stack : List Machine.Continuation) (mem : Memory) :
    Machine.advance program policy caller stack mem =
      .ok (.next {caller with pc := if policy.admitParallel then site.leftPC else site.unstarted} stack mem) := by
  have gate := (site_calls _ _ _ admitted).2.1
  cases allowed : policy.admitParallel <;>
    simp [Machine.advance, gate, runOp, allowed, bind, Except.bind, pure, Except.pure]

end Vive.Core.Reference.ParallelReturn
