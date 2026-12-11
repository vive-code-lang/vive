import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.Reference.Machine
import Vive.Core.Reference.Operations
import Vive.Core.Range.Restoration
import Vive.Memory.Spans

/-! Transfer of a live resource from a caller into an ordinary call frame. -/
namespace Vive.Core.Reference.CallCustody

/-- On entry every passed slot in the suspended caller is vacant. Unpassed slots
    retain their complete values, including owned children inside aggregates. -/
theorem saved_slot (s : Slots) (args : List Nat) (i : Nat) :
    (moveArgs s args)[i]?.join = if i ∈ args then none else s[i]?.join := by
  induction args generalizing s with
  | nil => simp [moveArgs]
  | cons a rest ih =>
    change (moveArgs (s.set! a none) rest)[i]?.join = _
    rw [ih]
    by_cases later : i ∈ rest
    · simp [later]
    · by_cases same : a = i
      · subst a
        by_cases inside : i < s.size <;>
          simp [later, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, inside]
      · simp [later, same, Ne.symm same, Array.set!_eq_setIfInBounds]

/-- A successful call prepares a whole non-byte-view argument without replacing
    its value. This still holds when other formals narrow or repeat byte views. -/
theorem entered_slot (prepared : prepareCall s args windows = .ok (some (actual, parents)))
    (position : (i,j) ∈ args.zipIdx) (held : s[i]! = some v)
    (whole : ∀ view, v ≠ .byteView view) :
    (entrySlots callee actual)[j]? = some (some v) ∧ ∀ view, (j,view) ∉ parents := by
  obtain ⟨projected, original⟩ := prepare_projection prepared position
  have uncaptured : ∀ view, (j,view) ∉ parents := by
    intro view member
    have eq := original view member
    rw [held] at eq
    exact whole view (Option.some.inj eq).symm
  refine ⟨?_, uncaptured⟩
  have inside : j < actual.size := by
    rw [prepare_size prepared]
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp position)).1
  rw [entrySlots, Array.getElem?_append_left inside]
  rcases projected with unchanged | ⟨view, saved⟩
  · simpa [held] using unchanged
  · exact False.elim (uncaptured view saved)

/-- An actual call step that pushes a frame can only give the callee bytes from
    the original caller slot, including when multiple windows name the same slot. -/
theorem call_byte_subspan (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory) {next : Machine.Frame}
    {saved : Machine.Continuation} {mem' : Memory} {i j : Nat} {child : ByteView}
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (stepped : Machine.advance program policy f stack mem = .ok (.next next (saved :: stack) mem'))
    (arg : args[j]? = some i) (live : next.slots[j]? = some (some (.byteView child))) :
    ∃ parent : ByteView, f.slots[i]! = some (.byteView parent) ∧
      (Memory.Span.mk child.region child.start child.length).within ⟨parent.region, parent.start, parent.length⟩ := by
  cases prepared : prepareCall f.slots args windows with
  | error msg => simp [Machine.advance,site,prepared,bind,Except.bind] at stepped
  | ok result =>
    cases result with
    | none =>
      simp [Machine.advance,site,prepared,bind,Except.bind,pure,Except.pure] at stepped
    | some pair =>
      obtain ⟨actual,parents⟩ := pair
      cases resolved : Machine.findProc program name with
      | error msg => simp [Machine.advance,site,prepared,resolved,bind,Except.bind] at stepped
      | ok callee =>
        by_cases foreign : callee.decl.nativeLeaf.isSome
        · simp [Machine.advance,site,prepared,resolved,foreign,bind,Except.bind,throw] at stepped
        · simp only [Machine.advance,site,prepared,resolved,foreign,bind,Except.bind,pure,Except.pure] at stepped
          cases stepped
          have inside : j < actual.size := by
            rw [prepare_size prepared]
            exact (List.getElem?_eq_some_iff.mp arg).1
          have inArgs : actual[j]? = some (some (.byteView child)) := by
            simpa [Machine.frame,entrySlots,Array.getElem?_append_left inside] using live
          exact prepare_byte_view prepared arg inArgs

/-- If the caller's views were disjoint, two callee arguments obtained from
    them cannot name the same byte at any valid pair of offsets. -/
theorem call_disjoint_bytes (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory) {next : Machine.Frame}
    {saved : Machine.Continuation} {mem' : Memory} {i j k l : Nat}
    {left right leftParent rightParent : ByteView}
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (stepped : Machine.advance program policy f stack mem = .ok (.next next (saved :: stack) mem'))
    (leftArg : args[j]? = some i) (rightArg : args[l]? = some k)
    (leftOrigin : f.slots[i]! = some (.byteView leftParent))
    (rightOrigin : f.slots[k]! = some (.byteView rightParent))
    (apart : (Memory.Span.mk leftParent.region leftParent.start leftParent.length).disjoint
      ⟨rightParent.region, rightParent.start, rightParent.length⟩)
    (leftLive : next.slots[j]? = some (some (.byteView left)))
    (rightLive : next.slots[l]? = some (some (.byteView right))) :
    ∀ a b, a < left.length → b < right.length → (left.region, left.start + a) ≠ (right.region, right.start + b) := by
  obtain ⟨_,source,leftInside⟩ := call_byte_subspan program policy f stack mem site stepped leftArg leftLive
  rw [leftOrigin] at source
  cases source
  obtain ⟨_,source,rightInside⟩ := call_byte_subspan program policy f stack mem site stepped rightArg rightLive
  rw [rightOrigin] at source
  cases source
  exact Memory.Span.disjoint_iff.mp (Memory.Span.disjoint_subspans apart leftInside rightInside)

/-- The complete ordinary argument checker uses a unique source index for a
    formal that needs exclusive transfer. The resolved type can be generic. -/
theorem plain_once {indices : List Nat} {formals : List Slot} (bindings : List (String × Ty))
    (arity : indices.length = formals.length)
    (admitted : checkCallArgs (.ofProc d) indices (callArguments indices formals bindings) = .ok ())
    (parameter : (i, formal) ∈ callArguments indices formals bindings)
    (linear : formal.requiresUniqueActual = true) : indices.count i = 1 := by
  have valid := (checkCallArg_admitted (checkCallArgs_member admitted _ parameter)).1
  have slots := ByteRanges.callArguments_slots bindings arity
  have member : i ∈ indices := slots ▸ List.mem_map.mpr ⟨_, parameter, rfl⟩
  have positive := List.count_pos_iff.mpr member
  simp [linear] at valid
  omega

private theorem window_slots {actuals : List (Nat × Option CallWindow)} {formals : List Slot}
    (bindings : List (String × Ty)) (arity : actuals.length = formals.length) :
    (actuals.zipWith (fun (i,w) (f : Slot) => (⟨i, f.ty.subst bindings, w⟩ : WindowActual)) formals).map
      WindowActual.slot = actuals.map Prod.fst := by
  induction actuals generalizing formals with
  | nil => rfl
  | cons a rest ih =>
    cases formals with
    | nil => simp at arity
    | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at arity
      simpa [List.zipWith] using congrArg (List.cons a.1) (ih arity)

/-- Projecting another byte argument changes the check used for the whole call.
    A resource parameter still occurs exactly once among the resolved slots. -/
theorem window_once {actuals : List (Nat × Option CallWindow)} {formals : List Slot}
    (bindings : List (String × Ty)) (arity : actuals.length = formals.length)
    (resolved : typed = actuals.zipWith (fun (i,w) (f : Slot) => ⟨i, f.ty.subst bindings, w⟩) formals)
    (admitted : checkWindowArgs (.ofProc d) typed = .ok ()) (parameter : a ∈ typed)
    (scalar : a.formal.isScalar = false) (view : a.formal.isByteView = false) :
    (actuals.map Prod.fst).count a.slot = 1 := by
  rw [← window_slots bindings arity, ← resolved]
  clear resolved arity actuals formals bindings
  have pairs := checkWindowArgs_pairs admitted
  clear admitted
  induction typed with
  | nil => simp at parameter
  | cons head tail ih =>
    obtain ⟨different, rest⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp parameter with same | inTail
    · subst head
      have absent : a.slot ∉ tail.map WindowActual.slot := by
        intro member
        obtain ⟨b, hb, same⟩ := List.mem_map.mp member
        have ok := different b hb
        simp [WindowActual.compatible, same, scalar, view] at ok
      simp [List.count_eq_zero.mpr absent]
    · have ne : head.slot ≠ a.slot := by
        intro same
        have ok := different a inTail
        simp [WindowActual.compatible, same, scalar, view] at ok
      simpa [ne] using ih inTail rest

/-- A window refusal occurs before any value is moved or any new frame exists. -/
theorem refusal_keeps_caller (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory)
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (refused : prepareCall f.slots args windows = .ok none) :
    Machine.advance program policy f stack mem = .ok (.next { f with pc := no } stack mem) := by
  simp [Machine.advance, site, refused, bind, Except.bind, pure, Except.pure]

/-- The single occurrence of an argument index determines its formal position. -/
theorem unique_position {args : List Nat} {i j k : Nat} (once : args.count i = 1)
    (atJ : args[j]? = some i) (atK : args[k]? = some i) : j = k := by
  have absent {rest : List Nat} {p : Nat} (one : (i :: rest).count i = 1)
      (later : rest[p]? = some i) : False := by
    have positive := List.count_pos_iff.mpr (List.mem_of_getElem? later)
    simp at one
    omega
  induction args generalizing j k with
  | nil => simp at atJ
  | cons a more ih =>
    cases j <;> cases k
    · rfl
    · have head : a = i := by simpa using atJ
      subst a
      exact False.elim (absent once (by simpa using atK))
    · have head : a = i := by simpa using atK
      subst a
      exact False.elim (absent once (by simpa using atJ))
    · rename_i j k
      have left : more[j]? = some i := by simpa using atJ
      have right : more[k]? = some i := by simpa using atK
      have other : a ≠ i := by
        intro same
        subst a
        exact absent once left
      exact congrArg Nat.succ (ih (by simpa [other] using once) left right)

/-- The reference machine actually installs both frames at this call step. A
    whole value at a unique actual has one argument position, moves intact to the
    callee, and leaves a vacant slot in the saved caller on the fault stack. -/
theorem call_transfers (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (mem : Memory)
    (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall f.slots args windows = .ok (some (actual, parents)))
    (resolved : Machine.findProc program name = .ok callee)
    (ordinary : callee.decl.nativeLeaf.isSome = false)
    (position : (i,j) ∈ args.zipIdx) (held : f.slots[i]! = some v)
    (whole : ∀ view, v ≠ .byteView view)
    (unique : args.count i = 1) :
    ∃ next saved, Machine.advance program policy f stack mem = .ok (.next next (saved :: stack) mem) ∧
      next.slots[j]? = some (some v) ∧ saved.caller.slots[i]?.join = none ∧
      (∀ k, args[k]? = some i → k = j) ∧
      (∀ view, (j,view) ∉ saved.parents) ∧
      (∀ k, k ∉ args → saved.caller.slots[k]?.join = f.slots[k]?.join) := by
  have entry := entered_slot (callee := callee) prepared position held whole
  refine ⟨Machine.frame callee actual, ⟨{ f with slots := moveArgs f.slots args }, args, parents, yes, no⟩,
    ?_, entry.1, ?_, fun _ atK => unique_position unique atK (List.mem_zipIdx_iff_getElem?.mp position),
    entry.2, ?_⟩
  · simp [Machine.advance, site, prepared, resolved, ordinary, bind, Except.bind, pure, Except.pure]
  · change (moveArgs f.slots args)[i]?.join = none
    rw [saved_slot, if_pos (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp position))]
  · intro k unpassed
    change (moveArgs f.slots args)[k]?.join = f.slots[k]?.join
    rw [saved_slot, if_neg unpassed]

/-- Both ordinary exits restore the current value of a unique resource argument.
    It can be the original value, a replacement, or vacant after consumption. -/
theorem return_transfers (program : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (saved : Machine.Continuation) (rest : List Machine.Continuation) (mem : Memory)
    (site : f.proc.code[f.pc]? = some (.ret ok)) (layout : saved.args = front ++ i :: later)
    (unique : saved.args.count i = 1) (inside : i < saved.caller.slots.size)
    (whole : ∀ view, (front.length,view) ∉ saved.parents) :
    ∃ resumed, Machine.advance program policy f (saved :: rest) mem = .ok (.next resumed rest mem) ∧
      resumed.slots[i]? = some f.slots[front.length]! ∧ resumed.pc = (if ok then saved.yes else saved.no) := by
  let slots := restoreArgs saved.caller.slots saved.args (restoreParents saved.parents f.slots)
  refine ⟨{ saved.caller with pc := if ok then saved.yes else saved.no, slots }, ?_, ?_, rfl⟩
  · simp [Machine.advance, site, slots, pure, Except.pure]
  · have absent : i ∉ later := by
      rw [layout, List.count_append, List.count_cons_self] at unique
      apply List.count_eq_zero.mp
      omega
    have plain := restoreParents_other saved.parents f.slots (j := front.length) (by
      rintro ⟨pos,view⟩ member equal
      exact whole view (equal ▸ member))
    change (restoreArgs saved.caller.slots saved.args (restoreParents saved.parents f.slots))[i]? = _
    rw [layout, Range.restore_last_actual _ _ _ _ _ inside absent]
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, plain]

end Vive.Core.Reference.CallCustody
