import Vive.Values.Reference.Primitive

/-! Call arguments, byte-window projection and restoration on ordinary returns. -/
namespace Vive.Values
namespace Reference

private def ByteView.window (parent : ByteView) (start count : Nat) : Option ByteView :=
  if start > parent.length || count > parent.length - start then none else
    some { parent with start := if count == 0 then parent.start else parent.start + start, length := count }

/-- A call moves its arguments out of the caller, then restores exactly those
    slots on either ordinary return. The callee can change every passed slot. -/
def moveArgs (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun s i => s.set! i none) slots

def restoreArgs (saved : Slots) (args : List Nat) (returned : Slots) : Slots :=
  args.zipIdx.foldl (fun (s : Slots) (i,j) => s.set! i returned[j]!) saved

private def restoreArgsDirect (saved : Slots) (args : List Nat) (returned : Slots) : Slots :=
  go args 0 saved
where
  go : List Nat → Nat → Slots → Slots
    | [], _, s => s
    | i :: rest, j, s => go rest (j + 1) (s.set! i returned[j]!)

@[csimp] private theorem restoreArgs_eq_direct : restoreArgs = restoreArgsDirect := by
  funext saved args returned
  have go (xs : List Nat) (j : Nat) (s : Slots) :
      (xs.zipIdx j).foldl (fun (s : Slots) (i,k) => s.set! i returned[k]!) s =
        restoreArgsDirect.go returned xs j s := by
    induction xs generalizing j s with
    | nil => rfl
    | cons i rest ih => exact ih (j + 1) (s.set! i returned[j]!)
  exact go args 0 saved

end Reference

open Reference

private def prepareWindows (slots : Slots) (args : List Nat) :
    List CallWindow → Slots → List (Nat × ByteView) → Result (Option (Slots × List (Nat × ByteView)))
  | [], values, parents => pure (some (values,parents))
  | w :: ws, values, parents => do
    let parent ← readByteView slots args[w.position]!
    let start := (← readArg slots w.start).toNat
    let count := (← readArg slots w.count).toNat
    let some child := parent.window start count | return none
    prepareWindows slots args ws (values.set! w.position (some (.byteView child))) ((w.position,parent)::parents)

private def gatherArgs (slots : Slots) (args : List Nat) : Slots :=
  (args.map (fun i => slots[i]!)).toArray

private def gatherArgsDirect (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun out i => out.push slots[i]!) (Array.emptyWithCapacity args.length)

@[csimp] private theorem gatherArgs_eq_direct : gatherArgs = gatherArgsDirect := by
  funext slots args
  unfold gatherArgs gatherArgsDirect
  rw [← List.foldl_map (f := fun i => slots[i]!) (g := Array.push), List.foldl_push]
  simp [Array.emptyWithCapacity]

/-- Evaluate windows against the untouched caller and retain every parent
    descriptor for restoration on either ordinary callee return. -/
def Reference.prepareCall (slots : Slots) (args : List Nat) (windows : List CallWindow) :=
  prepareWindows slots args windows (gatherArgs slots args) []

theorem Reference.prepare_empty (s : Slots) (args : List Nat) :
    prepareCall s args [] = .ok (some ((args.map (fun i => s[i]!)).toArray,[])) := rfl

def Reference.restoreParents (views : List (Nat × ByteView)) (returned : Slots) : Slots :=
  views.foldl (fun s (i,view) => s.set! i (some (.byteView view))) returned

/-- Restoring captured byte descriptors leaves every other returned slot intact. -/
theorem Reference.restoreParents_other (parents : List (Nat × ByteView)) (s : Slots)
    (outside : ∀ pair ∈ parents, pair.1 ≠ j) : (restoreParents parents s)[j]? = s[j]? := by
  induction parents generalizing s with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,view⟩ := p
    have different : i ≠ j := outside (i,view) (by simp)
    change (restoreParents tail (s.set! i (some (.byteView view))))[j]? = _
    rw [ih _ (fun p h => outside p (List.mem_cons_of_mem _ h))]
    simp [Array.set!_eq_setIfInBounds,different]

private def initialLocal (s : Slot) : Option Reference.Value :=
  s.byteLiteral.map fun literal => .byteView ⟨literal.region, 0, literal.data.size⟩

def Reference.entrySlots (p : CheckedProc) (args : Slots) : Slots :=
  args ++ p.decl.locals.toArray.map initialLocal

/-- Apart from arguments, the only live values at entry are immutable byte literals. -/
theorem Reference.entry_local_byte (p : CheckedProc) (args : Slots) (i : Nat)
    (localSlot : args.size ≤ i) (live : (entrySlots p args)[i]? = some (some v)) :
    ∃ view, v = .byteView view := by
  rw [entrySlots, Array.getElem?_append_right localSlot, Array.getElem?_map] at live
  cases found : p.decl.locals.toArray[i - args.size]? with
  | none => simp [found] at live
  | some localDecl =>
    cases literal : localDecl.byteLiteral with
    | none => simp [found, initialLocal, literal] at live
    | some b =>
      have same : Value.byteView ⟨b.region, 0, b.data.size⟩ = v := by
        simpa [found, initialLocal, literal] using live
      exact ⟨_, same.symm⟩

/-- An initialized local is an immutable byte descriptor. Word locals still
    enter vacant, including those selected for narrow arithmetic. -/
theorem Reference.entry_local_not_word (p : CheckedProc) (args : Slots) (i : Nat)
    (localSlot : args.size ≤ i) (v : UInt64) :
    (entrySlots p args)[i]? ≠ some (some (.word v)) := by
  intro live
  obtain ⟨_, impossible⟩ := entry_local_byte p args i localSlot live
  contradiction

private def WholeSource (before after : Slots) : Prop :=
  ∀ (j : Nat) (v : Value), (∀ (view : ByteView), v ≠ .byteView view) → after[j]? = some (some v) → before[j]? = some (some v)

private theorem window_source (s : Slots) (i : Nat) (view : ByteView) :
    WholeSource s (s.set! i (some (.byteView view))) := by
  intro j v whole live
  by_cases same : i = j
  · subst j
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self] at live
    split at live
    · exact False.elim (whole view (Option.some.inj (Option.some.inj live)).symm)
    · contradiction
  · simpa [Array.set!_eq_setIfInBounds, same] using live

private theorem prepared_frame {slots : Slots} {args : List Nat} (windows : List CallWindow) :
    ∀ {initial parents actual kept}, prepareWindows slots args windows initial parents = .ok (some (actual,kept)) →
    actual.size = initial.size ∧ (∀ j, (∀ w ∈ windows, w.position ≠ j) → (∀ pair ∈ parents, pair.1 ≠ j) →
      actual[j]? = initial[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j) ∧ WholeSource initial actual := by
  induction windows with
  | nil => intro _ _ _ _ done; cases done; exact ⟨rfl, fun _ _ outside => ⟨rfl, outside⟩, fun _ _ _ live => live⟩
  | cons w ws ih =>
    intro initial parents actual kept done
    obtain ⟨parent,_,next⟩ := bind_ok done
    obtain ⟨a,_,next⟩ := bind_ok next
    obtain ⟨n,_,next⟩ := bind_ok next
    cases narrowed : parent.window a.toNat n.toNat with
    | none => simp [narrowed,pure,Except.pure] at next
    | some child =>
      have step : prepareWindows slots args ws (initial.set! w.position (some (.byteView child)))
          ((w.position,parent)::parents) = .ok (some (actual,kept)) := by simpa [narrowed] using next
      obtain ⟨size, stable, origins⟩ := ih step
      refine ⟨by simpa [Array.set!_eq_setIfInBounds] using size, ?_, ?_⟩
      · intro j plain outside
        have different := plain w (by simp)
        have unchanged := stable j (fun v h => plain v (List.mem_cons_of_mem _ h)) (by
          intro pair member
          rcases List.mem_cons.mp member with rfl | h
          · exact different
          · exact outside pair h)
        simpa [Array.set!_eq_setIfInBounds, different] using unchanged
      · intro j v whole live
        exact window_source initial w.position child j v whole (origins j v whole live)

theorem Reference.prepare_size (done : prepareCall s args windows = .ok (some (actual,kept))) :
    actual.size = args.length := by simpa [gatherArgs] using (prepared_frame windows done).1

/-- A plain actual keeps its complete value on entry and has no window
    parent to restore at its formal position. -/
theorem Reference.prepare_plain (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) :
    actual[j]? = (args.map (fun i => s[i]!)).toArray[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j :=
  (prepared_frame windows done).2.1 j plain (by simp)

/-- A whole value found among prepared arguments always comes from the indicated
    caller slot. Window projection cannot introduce another such value. -/
theorem Reference.prepare_whole_source {v : Value} {j : Nat} (done : prepareCall s args windows = .ok (some (actual, parents)))
    (whole : ∀ view, v ≠ .byteView view) (live : actual[j]? = some (some v)) :
    ∃ i, args[j]? = some i ∧ s[i]! = some v := by
  have original := (prepared_frame windows done).2.2 j v whole live
  cases index : args[j]? with
  | none => simp [gatherArgs, List.getElem?_toArray, List.getElem?_map, index] at original
  | some i => exact ⟨i, rfl, by simpa [gatherArgs, List.getElem?_toArray, List.getElem?_map, index] using original⟩

private theorem view_slot {slots : Slots} (h : readByteView slots i = .ok v) :
    slots[i]! = some (.byteView v) := by
  obtain ⟨value,live,done⟩ := bind_ok h
  cases value <;> try contradiction
  case byteView other =>
    cases done
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
    cases slot : slots[i]? with
    | none => simp [liveAt,slot] at live
    | some entry =>
      cases entry with
      | none => simp [liveAt,slot] at live
      | some value =>
        simp [liveAt,slot] at live
        simpa using live

/-- Child window descriptors may differ on entry. Every saved parent for one
    position is read from the untouched caller, even if views are repeated. -/
private theorem projected_actual {slots : Slots} {args : List Nat} {i j : Nat}
    (arg : args[j]? = some i) (windows : List CallWindow) :
    ∀ {initial parents actual kept}, prepareWindows slots args windows initial parents = .ok (some (actual,kept)) →
    (initial[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ parents) →
    (∀ v, (j,v) ∈ parents → some (.byteView v) = slots[i]!) →
    (actual[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ kept) ∧
      ∀ v, (j,v) ∈ kept → some (.byteView v) = slots[i]! := by
  induction windows with
  | nil => intro _ _ _ _ done atSlot parents; cases done; exact ⟨atSlot,parents⟩
  | cons w ws ih =>
    intro initial parents actual kept done atSlot saved
    obtain ⟨parent,read,next⟩ := bind_ok done
    obtain ⟨a,_,next⟩ := bind_ok next
    obtain ⟨n,_,next⟩ := bind_ok next
    cases narrowed : parent.window a.toNat n.toNat with
    | none => simp [narrowed,pure,Except.pure] at next
    | some child =>
      have step : prepareWindows slots args ws (initial.set! w.position (some (.byteView child)))
          ((w.position,parent)::parents) = .ok (some (actual,kept)) := by simpa [narrowed] using next
      apply ih step
      · by_cases same : w.position = j
        · right; exact ⟨parent,by simp [same]⟩
        · rcases atSlot with eq | ⟨v,member⟩
          · left; simpa [Array.set!_eq_setIfInBounds,same] using eq
          · right; exact ⟨v,List.mem_cons_of_mem _ member⟩
      · intro v member
        rcases List.mem_cons.mp member with pair | member
        · obtain ⟨pos,view⟩ := Prod.mk.inj pair
          have atArg : args[w.position]! = i := by
            rw [← pos,List.getElem!_eq_getElem?_getD,arg]; rfl
          rw [atArg] at read
          simpa [view] using (view_slot read).symm
        · exact saved v member

theorem Reference.prepare_projection (done : prepareCall s args windows = .ok (some (actual,parents)))
    (pair : (i,j) ∈ args.zipIdx) :
    (actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]! := by
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  apply projected_actual atArg windows done _ (by simp)
  left; simp [gatherArgs,List.getElem?_toArray,List.getElem?_map, atArg]

theorem Reference.moveArgs_size (s : Slots) (args : List Nat) : (moveArgs s args).size = s.size :=
  args.foldlRecOn (motive := fun t : Slots => t.size = s.size) _ rfl fun _ size _ _ => by
    simpa [Array.set!_eq_setIfInBounds] using size

theorem Reference.restoreArgs_size (s : Slots) (args : List Nat) (returned : Slots) :
    (restoreArgs s args returned).size = s.size :=
  args.zipIdx.foldlRecOn (motive := fun t : Slots => t.size = s.size) _ rfl fun _ size pair _ => by
    cases pair
    simpa [Array.set!_eq_setIfInBounds] using size

end Vive.Values
