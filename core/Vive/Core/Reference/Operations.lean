import Vive.Core.IR.Program
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.CallSlots

/-! Call arguments, byte-window projection and restoration on ordinary returns. -/
namespace Vive.Core
namespace Reference

private def ByteView.Within (child parent : ByteView) : Prop :=
  child.region = parent.region ∧ parent.start ≤ child.start ∧
    child.start + child.length ≤ parent.start + parent.length

theorem ByteView.window_within {parent child : ByteView} {start count : Nat}
    (selected : parent.window start count = some child) :
    child.Within parent := by
  by_cases outside : start + count > parent.length
  · simp [ByteView.window,outside] at selected
  simp [ByteView.window,outside] at selected
  subst child
  by_cases empty : count = 0 <;> simp [ByteView.Within, empty] <;> omega

/-- A call moves its arguments out of the caller, then restores exactly those
    slots on either ordinary return. The callee can change every passed slot. -/
def moveArgs (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun s i => s.set! i none) slots

/-- The reference scheduler transfers physical values and their associated
    bank histories using the same ordered list of actual arguments. -/
def gatherArgs [Inhabited α] (slots : Array α) (args : List Nat) : Array α :=
  (args.map (fun i => slots[i]!)).toArray

@[csimp] private theorem gatherArgs_eq_direct : @gatherArgs = @CallSlots.gather := by
  funext α inst slots args
  exact CallSlots.gather_eq slots args

@[simp] theorem gatherArgs_size [Inhabited α] (slots : Array α) (args : List Nat) :
    (gatherArgs slots args).size = args.length := by simp [gatherArgs]

def restoreArgs [Inhabited α] (saved : Array α) (args : List Nat) (returned : Array α) : Array α :=
  args.zipIdx.foldl (fun (s : Array α) (i,j) => s.set! i returned[j]!) saved

@[csimp] private theorem restoreArgs_eq_direct : @restoreArgs = @CallSlots.restore := by
  funext α inst saved args returned
  exact CallSlots.restore_eq saved args returned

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

/-- Evaluate windows against the untouched caller and retain every parent
    descriptor for restoration on either ordinary callee return. -/
def Reference.prepareCall (slots : Slots) (args : List Nat) (windows : List CallWindow) :=
  prepareWindows slots args windows (gatherArgs slots args) []

def Reference.windowRead (s : Slots) (w : CallWindow) :=
  (w.position,readArg s w.start,readArg s w.count)

/-- Transport the gathered arguments through window preflight. The
    projection must commute with installing a narrowed byte view. -/
theorem Reference.prepare_map {s t : Slots} {args : List Nat} (project : Slots → Slots)
    (actuals : (args.map (fun i => t[i]!)).toArray = project (args.map (fun i => s[i]!)).toArray)
    (writes : ∀ (xs : Slots) j v, (project xs).set! j (some (.byteView v)) = project (xs.set! j (some (.byteView v))))
    (views : ∀ w ∈ a, readByteView s args[w.position]! = readByteView t args[w.position]!)
    (equal : a.map (windowRead s) = b.map (windowRead t)) :
    prepareCall t args b = (prepareCall s args a).map (Option.map (fun (vs,ps) => (project vs,ps))) := by
  have gather : gatherArgs t args = project (gatherArgs s args) := actuals
  have go (a b : List CallWindow) (inputs ps)
      (views : ∀ w ∈ a, readByteView s args[w.position]! = readByteView t args[w.position]!)
      (eq : a.map (windowRead s) = b.map (windowRead t)) :
      prepareWindows t args b (project inputs) ps =
        (prepareWindows s args a inputs ps).map (Option.map (fun (vs,ps) => (project vs,ps))) := by
    induction a generalizing b inputs ps with
    | nil => cases b <;> first | rfl | cases eq
    | cons w ws ih =>
      cases b with
      | nil => cases eq
      | cons v rest =>
        simp only [List.map_cons,List.cons.injEq,windowRead,Prod.mk.injEq] at eq
        obtain ⟨⟨place,start,count⟩,tail⟩ := eq
        obtain ⟨parent,more⟩ := List.forall_mem_cons.mp views
        rw [place] at parent
        simp only [prepareWindows,place,parent,start,count]
        cases readByteView t args[v.position]! <;> try rfl
        cases readArg t v.start <;> try rfl
        cases readArg t v.count <;> try rfl
        simp only [bind,Except.bind]
        split <;> first | rfl | exact (by rw [writes]; exact ih _ _ _ more tail)
  simp only [prepareCall,gather,go a b _ _ views equal]

/-- The call preflight observes the actuals, the selected parent views and
the two bounds of each window, in order. The caller's other slots are private. -/
theorem Reference.prepare_same {s t : Slots} {args : List Nat}
    (actuals : ∀ i ∈ args, s[i]! = t[i]!)
    (views : ∀ w ∈ a, readByteView s args[w.position]! = readByteView t args[w.position]!)
    (equal : a.map (windowRead s) = b.map (windowRead t)) :
    prepareCall s args a = prepareCall t args b := by
  have gather := congrArg List.toArray (List.map_congr_left actuals)
  rw [prepare_map id gather.symm (fun _ _ _ => rfl) views equal]
  cases prepareCall s args a with
  | error _ => rfl
  | ok x => cases x <;> rfl

/-- Changing the homes of window bounds preserves the entire call
    preflight when their reads agree, including the refusal and saved parents. -/
theorem Reference.prepare_congr (s : Slots) (args : List Nat)
    (equal : a.map (windowRead s) = b.map (windowRead s)) :
    prepareCall s args a = prepareCall s args b :=
  prepare_same (fun _ _ => rfl) (fun _ _ => rfl) equal

theorem Reference.prepare_empty (s : Slots) (args : List Nat) :
    prepareCall s args [] = .ok (some ((args.map (fun i => s[i]!)).toArray,[])) := rfl

def Reference.restoreParents (views : List (Nat × ByteView)) (returned : Slots) : Slots :=
  views.foldl (fun s (i,view) => s.set! i (some (.byteView view))) returned

/-- A successful preflight writes child descriptors in source order and
    saves the corresponding parent descriptors in reverse order. -/
theorem Reference.prepare_regions (done : prepareCall s args windows = .ok (some (actual,parents)))
    (P : ByteRegion → Prop) (source : ∀ w ∈ windows, ∀ v, readByteView s args[w.position]! = .ok v → P v.region) :
    ∃ children, actual = restoreParents children ((args.map fun i => s[i]!).toArray) ∧
      children.map Prod.fst = windows.map (·.position) ∧
      parents.map Prod.fst = (windows.map (·.position)).reverse ∧
      (∀ c ∈ children, P c.2.region) ∧ (∀ p ∈ parents, P p.2.region) := by
  have go (ws : List CallWindow) (slots : Slots) (saved : List (Nat × ByteView))
      (ran : prepareWindows s args ws slots saved = .ok (some (actual,parents)))
      (permitted : ∀ w ∈ ws, ∀ v, readByteView s args[w.position]! = .ok v → P v.region)
      (earlier : ∀ p ∈ saved, P p.2.region) :
      ∃ children, actual = restoreParents children slots ∧
        children.map Prod.fst = ws.map (·.position) ∧
        parents.map Prod.fst = (ws.map (·.position)).reverse ++ saved.map Prod.fst ∧
        (∀ c ∈ children, P c.2.region) ∧ (∀ p ∈ parents, P p.2.region) := by
    induction ws generalizing slots saved with
    | nil => cases ran; exact ⟨[],rfl,rfl,rfl,by simp,earlier⟩
    | cons w ws ih =>
      obtain ⟨v,read,step⟩ := Result.bind_ok ran
      obtain ⟨first,_,step⟩ := Result.bind_ok step
      obtain ⟨count,_,step⟩ := Result.bind_ok step
      cases hit : v.window first.toNat count.toNat with
      | none => simp [hit,pure,Except.pure] at step
      | some child =>
        simp only [hit] at step
        obtain ⟨head,rest⟩ := List.forall_mem_cons.mp permitted
        have parent := head _ read
        have enclosed := (ByteView.window_within hit).1
        obtain ⟨children,applied,order,kept,inside,old⟩ :=
          ih _ _ step rest (List.forall_mem_cons.mpr ⟨parent,earlier⟩)
        exact ⟨(w.position,child) :: children,applied,by simp [order],by simpa [List.append_assoc] using kept,
          List.forall_mem_cons.mpr ⟨enclosed.symm ▸ parent,inside⟩,old⟩
  simpa only [gatherArgs,List.map_nil,List.append_nil] using go windows _ [] done source (by simp)

theorem Reference.prepare_views (done : prepareCall s args windows = .ok (some (actual,parents))) :
    ∃ children, actual = restoreParents children ((args.map fun i => s[i]!).toArray) ∧
      children.map Prod.fst = windows.map (·.position) ∧
      parents.map Prod.fst = (windows.map (·.position)).reverse := by
  obtain ⟨xs,typed,order,save,_⟩ := prepare_regions done (fun _ => True) (by intros; trivial)
  exact ⟨xs,typed,order,save⟩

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

def Reference.initialView (args : Slots) : ByteSource → Option ByteView
  | .literal b => some ⟨b.region, 0, b.data.size⟩
  | .input i => match args[i]?.join with | some (.byteView view) => some view | _ => none

private def initialLocal (args : Slots) (s : Slot) : Option Reference.Value :=
  (s.byteSource.bind (Reference.initialView args)).map .byteView

def Reference.entrySlots (p : CheckedProc) (args : Slots) : Slots :=
  args ++ p.decl.locals.toArray.map (initialLocal args)

/-- A local without a byte initializer contributes a vacant cell to the
new frame. An out-of-range slot also reads as vacant. -/
theorem Reference.entry_vacant {args : Slots} {proc : CheckedProc}
    (local_ : args.size ≤ i) (unbound : proc.decl.locals[i-args.size]?.all (·.byteSource.isNone)) :
    (entrySlots proc args)[i]?.join = none := by
  simp only [entrySlots,Array.getElem?_append_right local_,Array.getElem?_map,List.getElem?_toArray]
  cases h : proc.decl.locals[i-args.size]? <;> simp_all [initialLocal]

/-- These locals have no byte initializer and enter the reference frame vacant. -/
abbrev Reference.VacantLocals (p : CheckedProc) (count : Nat) : Prop :=
  p.decl.locals.length = count ∧ p.decl.locals.all (·.byteSource.isNone) = true

private theorem initialLocals_vacant (args : Slots) (locals : List Slot)
    (empty : locals.all (·.byteSource.isNone) = true) :
    locals.map (initialLocal args) = List.replicate locals.length none := by
  induction locals with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at empty
    have source : s.byteSource = none := Option.isNone_iff_eq_none.mp empty.1
    simp [initialLocal, source, ih empty.2, List.replicate_succ]

theorem Reference.entry_vacant_locals {p : CheckedProc} {count : Nat}
    (vacant : VacantLocals p count) (args : Slots) :
    entrySlots p args = args ++ Array.replicate count none := by
  unfold entrySlots
  congr 1
  apply Array.toList_inj.mp
  simpa [vacant.1] using initialLocals_vacant args p.decl.locals vacant.2

/-- Capturing an input preserves its region, start and length. -/
theorem Reference.entry_input_view (p : CheckedProc) (args : Slots) {j src : Nat} {s : Slot} {view : ByteView}
    (localSlot : p.decl.locals[j]? = some s) (source : s.byteSource = some (.input src))
    (input : args[src]? = some (some (Value.byteView view))) :
    (entrySlots p args)[args.size + j]? = some (some (Value.byteView view)) := by
  rw [entrySlots, Array.getElem?_append_right (by omega), Array.getElem?_map]
  rw [show args.size + j - args.size = j by omega]
  simp only [List.getElem?_toArray, localSlot, Option.map_some]
  simp [initialLocal, source, initialView, input]

/-- An initially live local holds an immutable descriptor, including a captured input. -/
theorem Reference.entry_local_byte (p : CheckedProc) (args : Slots) (i : Nat)
    (localSlot : args.size ≤ i) (live : (entrySlots p args)[i]? = some (some v)) :
    ∃ view, v = .byteView view := by
  rw [entrySlots, Array.getElem?_append_right localSlot, Array.getElem?_map] at live
  cases found : p.decl.locals.toArray[i - args.size]? with
  | none => simp [found] at live
  | some slot =>
    cases src : slot.byteSource.bind (initialView args) with
    | none => simp [found, initialLocal, src] at live
    | some view =>
      exact ⟨view, (by simpa [found, initialLocal, src] using live : Value.byteView view = v).symm⟩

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
    obtain ⟨parent,_,next⟩ := Result.bind_ok done
    obtain ⟨a,_,next⟩ := Result.bind_ok next
    obtain ⟨n,_,next⟩ := Result.bind_ok next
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

theorem Reference.view_slot {slots : Slots} (h : readByteView slots i = .ok v) :
    slots[i]! = some (.byteView v) := by
  obtain ⟨value,live,done⟩ := Result.bind_ok h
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

private def ViewsFrom (source : Option Value) (entry : Option (Option Value)) : Prop :=
  ∀ child, entry = some (some (.byteView child)) →
    ∃ parent, source = some (.byteView parent) ∧ child.Within parent

/-- All projections read the original caller, even when an argument position repeats. -/
private theorem projected_actual {slots : Slots} {args : List Nat} {i j : Nat}
    (arg : args[j]? = some i) (windows : List CallWindow) :
    ∀ {initial parents actual kept}, prepareWindows slots args windows initial parents = .ok (some (actual,kept)) →
    (initial[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ parents) →
    (∀ v, (j,v) ∈ parents → some (.byteView v) = slots[i]!) →
    ViewsFrom slots[i]! initial[j]? →
    ((actual[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ kept) ∧
      ∀ v, (j,v) ∈ kept → some (.byteView v) = slots[i]!) ∧ ViewsFrom slots[i]! actual[j]? := by
  induction windows with
  | nil => intro _ _ _ _ done atSlot parents views; cases done; exact ⟨⟨atSlot,parents⟩,views⟩
  | cons w ws ih =>
    intro initial parents actual kept done atSlot saved views
    obtain ⟨parent,read,next⟩ := Result.bind_ok done
    obtain ⟨a,_,next⟩ := Result.bind_ok next
    obtain ⟨n,_,next⟩ := Result.bind_ok next
    cases narrowed : parent.window a.toNat n.toNat with
    | none => simp [narrowed,pure,Except.pure] at next
    | some child =>
      have step : prepareWindows slots args ws (initial.set! w.position (some (.byteView child)))
          ((w.position,parent)::parents) = .ok (some (actual,kept)) := by simpa [narrowed] using next
      have original (same : w.position = j) : slots[i]! = some (.byteView parent) := by
        have atArg : args[w.position]! = i := by rw [same,List.getElem!_eq_getElem?_getD,arg]; rfl
        rw [atArg] at read
        exact view_slot read
      apply ih step
      · by_cases same : w.position = j
        · right; exact ⟨parent,by simp [same]⟩
        · rcases atSlot with eq | ⟨v,member⟩
          · left; simpa [Array.set!_eq_setIfInBounds,same] using eq
          · right; exact ⟨v,List.mem_cons_of_mem _ member⟩
      · intro v member
        rcases List.mem_cons.mp member with pair | member
        · obtain ⟨pos,view⟩ := Prod.mk.inj pair
          simpa [view] using (original pos.symm).symm
        · exact saved v member
      · intro seen live
        by_cases same : w.position = j
        · subst j
          have inside : w.position < initial.size := by
            simpa [Array.set!_eq_setIfInBounds] using (Array.getElem?_eq_some_iff.mp live).choose
          have agree : child = seen := by simpa [Array.set!_eq_setIfInBounds,inside] using live
          exact ⟨parent, original rfl, agree ▸ ByteView.window_within narrowed⟩
        · apply views seen
          simpa [Array.set!_eq_setIfInBounds,same] using live

private theorem projected_call (done : Reference.prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) :
    ((actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]!) ∧
    ViewsFrom s[i]! actual[j]? := by
  have original : (gatherArgs s args)[j]? = some s[i]! := by
    simp [gatherArgs,List.getElem?_toArray,List.getElem?_map,arg]
  apply projected_actual arg windows done (Or.inl original) (by simp)
  intro child live
  exact ⟨child, Option.some.inj (original.symm.trans live), ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩⟩

theorem Reference.prepare_projection (done : prepareCall s args windows = .ok (some (actual,parents)))
    (pair : (i,j) ∈ args.zipIdx) :
    (actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]! :=
  (projected_call done (List.mem_zipIdx_iff_getElem?.mp pair)).1

/-- A live byte argument in the actual callee frame belongs to the caller's original
    region and cannot address bytes before or past that caller's view. -/
theorem Reference.prepare_byte_view {s actual : Slots} {args : List Nat} {windows : List CallWindow}
    {parents : List (Nat × ByteView)} {i j : Nat} {child : ByteView} (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) (live : actual[j]? = some (some (.byteView child))) :
    ∃ parent, s[i]! = some (.byteView parent) ∧ child.region = parent.region ∧
      parent.start ≤ child.start ∧ child.start + child.length ≤ parent.start + parent.length :=
  (projected_call done arg).2 child live

def Reference.WindowInputs (slots : Slots) (xs : List Nat) (w : CallWindow) : Prop :=
  w.position < xs.length ∧ ∃ v i n, readByteView slots xs[w.position]! = .ok v ∧
    readArg slots w.start = .ok i ∧ readArg slots w.count = .ok n

def Reference.WindowSlice (s : Slots) (w : CallWindow) (parent child : ByteView) : Prop :=
  ∃ i n, readArg s w.start = .ok i ∧ readArg s w.count = .ok n ∧ parent.window i.toNat n.toNat = some child

theorem Reference.preparedInputs (ran : prepareCall s xs ws = .ok (some (actual,parents)))
    (bounds : ∀ w ∈ ws, w.position < xs.length) : ∀ w ∈ ws, WindowInputs s xs w := by
  suffices go : ∀ (ws : List CallWindow) (work : Slots) saved,
      prepareWindows s xs ws work saved = .ok (some (actual,parents)) →
      (∀ w ∈ ws, w.position < xs.length) → ∀ w ∈ ws, WindowInputs s xs w from go ws _ [] ran bounds
  intro windows
  induction windows with
  | nil => simp
  | cons first rest ih =>
    intro work saved step bound
    obtain ⟨_,view,next⟩ := Result.bind_ok step
    obtain ⟨_,start,next⟩ := Result.bind_ok next
    obtain ⟨_,length,more⟩ := Result.bind_ok next
    dsimp only at more
    split at more
    rotate_left
    · cases more
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp bound
    exact List.forall_mem_cons.mpr ⟨⟨here,_,_,_,view,start,length⟩,ih _ _ more later⟩

theorem Reference.prepare_fits (ws : List CallWindow)
    (fits : ∀ w ∈ ws, ∃ v a b, readByteView s xs[w.position]! = .ok v ∧
      readArg s w.start = .ok a ∧ readArg s w.count = .ok b ∧ a.toNat + b.toNat ≤ v.length) :
    ∃ values parents, prepareCall s xs ws = .ok (some (values,parents)) := by
  have go (windows : List CallWindow) (included : ∀ w ∈ windows, w ∈ ws) (slots parents) :
      ∃ values retained, prepareWindows s xs windows slots parents = .ok (some (values,retained)) := by
    induction windows generalizing slots parents with
    | nil => exact ⟨_,_,rfl⟩
    | cons w ws ih =>
      obtain ⟨v,a,b,view,first,n,cover⟩ := fits w (included w (.head _))
      simp only [prepareWindows,view,first,n,bind,Except.bind,ByteView.window,
        Nat.not_lt_of_ge cover,↓reduceIte]
      exact ih (fun w h => included w (.tail _ h)) _ _
  exact go ws (fun _ h => h) _ _

/-- Well-typed operands always have a preflight outcome. A successful
    preflight returns exactly the selected views of the untouched caller. -/
theorem Reference.prepare_exact (ws : List CallWindow) (ready : ∀ w ∈ ws, WindowInputs s xs w)
    (unique : (ws.map (·.position)).Nodup) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      ∀ w ∈ ws, ∃ v child, s[xs[w.position]!]! = some (.byteView v) ∧
        args[w.position]! = some (.byteView child) ∧ WindowSlice s w v child := by
  have go (windows : List CallWindow) (input : Slots) (parents : List (Nat × ByteView))
      (valid : ∀ w ∈ windows, WindowInputs s xs w) (size : input.size = xs.length)
      (separate : (windows.map (·.position)).Nodup) :
      prepareWindows s xs windows input parents = .ok none ∨
        ∃ args kept, prepareWindows s xs windows input parents = .ok (some (args,kept)) ∧
        (∀ w ∈ windows, ∃ v child, s[xs[w.position]!]! = some (.byteView v) ∧
          args[w.position]! = some (.byteView child) ∧ WindowSlice s w v child) ∧
        ∀ j ∉ windows.map (·.position), args[j]! = input[j]! := by
    induction windows generalizing input parents with
    | nil => exact .inr ⟨_,_,rfl,by simp,by simp⟩
    | cons w ws ih =>
      obtain ⟨inside,v,i,n,view,start,count⟩ := valid w List.mem_cons_self
      have room : w.position < input.size := size.symm ▸ inside
      obtain ⟨only,apart⟩ := List.nodup_cons.mp separate
      simp only [prepareWindows,view,start,count,bind,Except.bind]
      cases narrowed : v.window i.toNat n.toNat with
      | none => exact .inl rfl
      | some child =>
        let updated := input.set! w.position (some (.byteView child))
        rcases ih updated ((w.position,v) :: parents) (fun x hit => valid x (.tail _ hit))
          (by simp [updated,Array.set!_eq_setIfInBounds,size]) apart with refused|⟨args,kept,done,all,other⟩
        · exact .inl refused
        refine .inr ⟨args,kept,done,?_,?_⟩
        · intro x hit
          rcases List.mem_cons.mp hit with eq|member
          · subst x
            refine ⟨v,child,view_slot view,?_,i,n,start,count,narrowed⟩
            rw [other w.position only]
            simp [updated,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,room]
          · exact all x member
        · intro j different
          simp only [List.map_cons,List.mem_cons,not_or] at different
          rw [other j different.2]
          simp [updated,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Ne.symm different.1]
  rcases go ws (gatherArgs s xs) [] ready (by simp [gatherArgs]) unique with no|⟨_,_,yes,all,_⟩
  · exact .inl no
  · exact .inr ⟨_,_,yes,all⟩

theorem Reference.moveArgs_size (s : Slots) (args : List Nat) : (moveArgs s args).size = s.size :=
  args.foldlRecOn (motive := fun t : Slots => t.size = s.size) _ rfl fun _ size _ _ => by
    simpa [Array.set!_eq_setIfInBounds] using size

theorem Reference.restoreArgs_size [Inhabited α] (s : Array α) (args : List Nat) (returned : Array α) :
    (restoreArgs s args returned).size = s.size :=
  args.zipIdx.foldlRecOn (motive := fun t : Array α => t.size = s.size) _ rfl fun _ size pair _ => by
    cases pair
    simpa [Array.set!_eq_setIfInBounds] using size

/-- Even if several windows name the same position, its final descriptor
    has the length of one successful request. Other positions are unchanged. -/
theorem Reference.prepared_extent (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) :
    ((∀ w ∈ windows, w.position ≠ j) ∧ actual[j]? = some s[i]!) ∨
    ∃ w ∈ windows, ∃ child count, w.position = j ∧ readArg s w.count = .ok count ∧
      actual[j]? = some (some (.byteView child)) ∧ child.length = count.toNat := by
  have locate (ws : List CallWindow) (before : Slots) (saved : List (Nat × ByteView))
      (inside : j < before.size)
      (ran : prepareWindows s args ws before saved = .ok (some (actual,parents))) :
      ((∀ w ∈ ws, w.position ≠ j) ∧ actual[j]? = before[j]?) ∨
      ∃ w ∈ ws, ∃ child count, w.position = j ∧ readArg s w.count = .ok count ∧
        actual[j]? = some (some (.byteView child)) ∧ child.length = count.toNat := by
    induction ws generalizing before saved with
    | nil => cases ran; exact .inl ⟨by simp,rfl⟩
    | cons w rest ih =>
      obtain ⟨v,_,more⟩ := Result.bind_ok ran
      obtain ⟨start,_,more⟩ := Result.bind_ok more
      obtain ⟨count,read,more⟩ := Result.bind_ok more
      cases fit : v.window start.toNat count.toNat with
      | none => simp [fit,pure,Except.pure] at more
      | some child =>
        simp only [fit] at more
        rcases ih _ _ (by simpa [Array.set!_eq_setIfInBounds] using inside) more with
          ⟨plain,endAt⟩ | ⟨other,mem,found⟩
        · by_cases same : w.position = j
          · refine .inr ⟨w,by simp,child,count,same,read,?_,?_⟩
            · simpa [same,Array.set!_eq_setIfInBounds,inside] using endAt
            · unfold ByteView.window at fit
              split at fit <;> cases fit; rfl
          · exact .inl ⟨List.forall_mem_cons.mpr ⟨same,plain⟩,by simpa [Array.set!_eq_setIfInBounds,same] using endAt⟩
        · exact .inr ⟨other,.tail _ mem,found⟩
  have inside : j < (gatherArgs s args).size := by
    simpa [gatherArgs] using (List.getElem?_eq_some_iff.mp arg).1
  simpa [gatherArgs,List.getElem?_toArray,List.getElem?_map,arg] using locate windows _ [] inside done

end Vive.Core
