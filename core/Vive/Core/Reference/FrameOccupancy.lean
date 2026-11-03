import Vive.Core.Reference.ReturnInventory
import Vive.Core.Check.Flow
import Vive.Core.Check.SlotDeclarations
import Vive.Core.ReferenceHistory

/-! Relate the ownership checker to physical frames during resource transfers. -/
namespace Vive.Core.Reference.FrameOccupancy
open Check Reference

/-- Definite occupancy in a checker state agrees with the concrete frame. -/
structure Realizes (live : Check.Live) (slots : Slots) : Prop where
  size_eq : live.size = slots.size
  present : ∀ (i : Nat) (state : SlotState), live[i]? = some state → ∀ b : Bool, state.present = some b →
    slots[i]?.join.isSome = b

theorem Realizes.absent {i : Nat} (h : Realizes live slots) (vacant : live[i]! = .vacant) :
    slots[i]?.join = none := by
  by_cases inside : i < live.size
  · have state : live[i]? = some .vacant := by
      rw [getElem?_pos live i inside, ← getElem!_pos live i inside, vacant]
    have empty := h.present i .vacant state false rfl
    cases value : slots[i]?.join with
    | none => rfl
    | some x => rw [value] at empty; contradiction
  · have outside : ¬i < slots.size := h.size_eq ▸ inside
    simp [getElem?_neg slots i outside]

private theorem Realizes.put (h : Realizes live slots) (i : Nat) (state : SlotState) (v : Option Value)
    (observed : state.present = some v.isSome) :
    Realizes (live.set! i state) (slots.set! i v) := by
  constructor
  · simpa only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using h.size_eq
  · intro j current atJ b known
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at atJ ⊢
    by_cases same : i = j
    · subst j
      by_cases inside : i < live.size
      · have physical : i < slots.size := h.size_eq ▸ inside
        simp [inside] at atJ
        subst current
        simp [physical, observed] at known ⊢
        exact known
      · simp [inside] at atJ
    · simp only [same, if_false] at atJ ⊢
      exact h.present j current atJ b known

private theorem unchanged {action : Result Check.Live}
    (ok : (do return (← action, s)) = .ok (yes, no)) :
    action = .ok yes ∧ no = s := by
  cases h : action with
  | error e => simp [h, bind, Except.bind] at ok
  | ok next =>
    simp [h, bind, Except.bind, pure, Except.pure] at ok
    exact ⟨congrArg Except.ok ok.1, ok.2.symm⟩

private theorem checked_drop (admitted : Check.effect p d s (.drop i) = .ok (yes,no)) :
    yes = s.set! i .vacant ∧ no = s := by
  have ⟨ran,rest⟩ := unchanged admitted
  obtain ⟨_,_,final⟩ := Result.bind_ok ran
  exact ⟨(Except.ok.inj final).symm, rest⟩

private theorem checked_alloc (admitted : Check.effect p d s (.alloc i arg) = .ok (yes,no)) :
    yes = s.set! i .live ∧ no = s := by
  have ⟨ran,rest⟩ := unchanged admitted
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨_,_,final⟩ := Result.bind_ok ran
  exact ⟨(Except.ok.inj final).symm, rest⟩

private theorem checked_move (admitted : Check.effect p d s (.move src dst) = .ok (yes,no)) :
    no = s ∧ ∃ state : SlotState, state.present = some true ∧
      yes = (s.set! src .vacant).set! dst state := by
  have ⟨ran,rest⟩ := unchanged admitted
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  refine ⟨rest,?_⟩
  cases root : (Check.slotAt d dst).loanFrom with
  | none =>
    simp only [root] at ran
    exact ⟨.live, rfl, (Except.ok.inj ran).symm⟩
  | some rootName =>
    simp only [root] at ran
    obtain ⟨parent,_,ran⟩ := Result.bind_ok ran
    cases companion : (Check.slotAt d dst).secondView with
    | none =>
      simp only [companion] at ran
      obtain ⟨_,_,ran⟩ := Result.bind_ok ran
      obtain ⟨_,_,final⟩ := Result.bind_ok ran
      exact ⟨.borrowed parent, rfl, (Except.ok.inj final).symm⟩
    | some other =>
      simp only [companion] at ran
      obtain ⟨second,_,ran⟩ := Result.bind_ok ran
      obtain ⟨_,_,final⟩ := Result.bind_ok ran
      exact ⟨.paired parent second, rfl, (Except.ok.inj final).symm⟩

theorem move (h : Realizes s slots) (typed : Check.effect p d s (.move src dst) = .ok (yes,no))
    (ran : runOp policy slots mem (.move src dst) = .ok out) :
    Realizes (if out.ok then yes else no) out.slots := by
  obtain ⟨_,state,occupied,after⟩ := checked_move typed
  obtain ⟨value,_,result⟩ := Result.bind_ok ran
  cases result
  rw [after]
  exact (h.put src .vacant none rfl).put dst state (some value) occupied

theorem drop (h : Realizes s slots) (typed : Check.effect p d s (.drop i) = .ok (yes,no))
    (ran : runOp policy slots mem (.drop i) = .ok out) :
    Realizes (if out.ok then yes else no) out.slots := by
  obtain ⟨after,_⟩ := checked_drop typed
  obtain ⟨_,_,result⟩ := Result.bind_ok ran
  cases result
  rw [after]
  exact h.put i .vacant none rfl

theorem alloc (h : Realizes s slots) (typed : Check.effect p d s (.alloc dst size) = .ok (yes,no))
    (ran : runOp policy slots mem (.alloc dst size) = .ok out) :
    Realizes (if out.ok then yes else no) out.slots := by
  obtain ⟨after,refused⟩ := checked_alloc typed
  obtain ⟨_,_,(⟨edge,frame⟩|⟨edge,id,frame⟩)⟩ := alloc_frame ran
  · simpa only [edge, Bool.false_eq_true, if_false, refused, frame] using h
  · simp only [edge, if_true, after, frame]
    exact h.put dst .live _ rfl

private theorem entry_present {slot : Slot} (ran : Check.entrySlot d slot = .ok state) :
    state.present = some slot.live := by
  cases source : slot.live <;> cases root : slot.loanFrom <;>
    simp [Check.entrySlot, source, root, bind, Except.bind, pure, Except.pure] at ran
  all_goals try (subst state; rfl)
  rename_i rootName
  cases first : slotIndex d rootName with
  | error e => simp [first] at ran
  | ok parent =>
    cases companion : slot.secondView with
    | none =>
      cases origins : slot.otherOrigins.mapM (slotIndex d) with
      | error e => simp [first, declaredLoan, companion, origins, bind, Except.bind, pure, Except.pure] at ran
      | ok others =>
        simp [first, declaredLoan, companion, origins, bind, Except.bind, pure, Except.pure] at ran
        subst state
        cases others <;> rfl
    | some name =>
      cases second : slotIndex d name <;>
        simp [first, declaredLoan, companion, second, bind, Except.bind, pure, Except.pure] at ran
      subst state
      rfl

private theorem entry_bits {xs : List Slot} (ran : xs.mapM (Check.entrySlot d) = .ok ys) :
    ys.map SlotState.present = xs.map (fun slot => some slot.live) := by
  induction xs generalizing ys with
  | nil => cases ran; rfl
  | cons slot rest ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨state,head,remaining⟩ := Result.bind_ok ran
    obtain ⟨states,tail,done⟩ := Result.bind_ok remaining
    cases done
    simp only [List.map_cons, entry_present head, ih tail]

private theorem entry_map {d : Proc} {states : Check.Live}
    (typed : d.slots.toArray.mapM (Check.entrySlot d) = .ok states) :
    states.toList.map SlotState.present = d.slots.map (fun slot => some slot.live) := by
  rw [Array.mapM_eq_mapM_toList] at typed
  simp only [List.toList_toArray] at typed
  cases made : d.slots.mapM (Check.entrySlot d) with
  | error e => simp [made, Functor.map, Except.map] at typed
  | ok items =>
    simp [made, Functor.map, Except.map] at typed
    subst states
    simpa using entry_bits made

private theorem checkedEach {items : List α} {body : α → PUnit → Result (ForInStep PUnit)}
    {duty : α → Prop}
    (visit : ∀ x step, body x () = .ok step → step = .yield () ∧ duty x)
    (ran : forIn items () body = .ok ()) : ∀ x ∈ items, duty x := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨step,checked,rest⟩ := Result.bind_ok ran
    obtain ⟨rfl,holds⟩ := visit head step checked
    exact List.forall_mem_cons.mpr ⟨holds,ih rest⟩

theorem declared_locals (ran : Check.checkSlotDeclarations p d = .ok ()) :
    ∀ slot ∈ d.locals, slot.live = slot.byteSource.isSome ∧ slot.byteSource.all (·.admitted d.args) = true := by
  unfold Check.checkSlotDeclarations at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨u,locals,_⟩ := Result.bind_ok ran
  cases u
  refine checkedEach (duty := fun slot : Slot => slot.live = slot.byteSource.isSome ∧ slot.byteSource.all (·.admitted d.args) = true) ?_ locals
  intro slot step good
  cases source : slot.byteSource with
  | none =>
    cases live : slot.live <;>
      by_cases loan : (slot.loanFrom.isSome && (slot.ty.scopedRoots? p.records).isNone) = true <;>
      by_cases view : slot.ty.isByteView = true <;>
      simp [source, live, loan, view, bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at good ⊢ <;> exact good.symm
  | some b =>
    cases live : slot.live <;> cases valid : b.admitted d.args <;> by_cases bytes : (slot.ty == .bytes) = true <;>
      simp [source, live, valid, bytes, bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw] at good ⊢ <;> exact good.symm

/-- Live read-only byte parameters hold concrete byte descriptors. -/
def ByteInputs (d : Proc) (args : Slots) : Prop :=
  ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.ty = .bytes → a.live = true →
    ∃ view : ByteView, args[i]? = some (some (Value.byteView view))

private theorem entry_slot {j : Nat} (p : CheckedProc) (args : Slots)
    (arity : args.size = p.decl.args.length)
    (inputs : ∀ (i : Nat) (slot : Slot), p.decl.args[i]? = some slot →
      args[i]?.join.isSome = slot.live)
    (byteInputs : ByteInputs p.decl args)
    (locals : ∀ slot ∈ p.decl.locals, slot.live = slot.byteSource.isSome ∧ slot.byteSource.all (·.admitted p.decl.args) = true)
    (found : p.decl.slots[j]? = some slot) :
    (entrySlots p args)[j]?.join.isSome = slot.live := by
  by_cases formal : j < p.decl.args.length
  · rw [Proc.slots, List.getElem?_append_left formal] at found
    rw [entrySlots, Array.getElem?_append_left (by omega)]
    exact inputs _ _ found
  · have past : p.decl.args.length ≤ j := by omega
    rw [Proc.slots, List.getElem?_append_right past] at found
    rw [entrySlots, Array.getElem?_append_right (by omega), Array.getElem?_map, arity]
    simp only [List.getElem?_toArray, found, Option.map_some]
    obtain ⟨live,accepted⟩ := locals slot (List.mem_of_getElem? found)
    rw [live]
    change ((slot.byteSource.bind (initialView args)).map Value.byteView).isSome = slot.byteSource.isSome
    cases b : slot.byteSource with
    | none => simp [b]
    | some init =>
      cases init with
      | literal val => simp [initialView]
      | input src =>
        cases param : p.decl.args[src]? with
        | none => simp [b,ByteSource.admitted,param] at accepted
        | some root =>
          have both : root.ty = .bytes ∧ root.live = true := by simpa [b,ByteSource.admitted,param] using accepted
          obtain ⟨view,present⟩ := byteInputs src root param both.1 both.2
          simp [initialView,present]

/-- The shape of incoming arguments is the host/caller precondition. Normal
    locals start empty, and immutable views start with their declared descriptor. -/
theorem entry (p : CheckedProc) (args : Slots)
    (typed : p.decl.slots.toArray.mapM (Check.entrySlot p.decl) = .ok states)
    (arity : args.size = p.decl.args.length)
    (inputs : ∀ (i : Nat) (slot : Slot), p.decl.args[i]? = some slot →
      args[i]?.join.isSome = slot.live)
    (byteInputs : ByteInputs p.decl args)
    (declarations : Check.checkSlotDeclarations source p.decl = .ok ()) :
    Realizes states (entrySlots p args) := by
  have locals := declared_locals declarations
  have bits := entry_map typed
  constructor
  · have len := congrArg List.length bits
    simpa [entrySlots, arity, Proc.slots] using len
  · intro i state atI b known
    have cell := congrArg (fun xs : List (Option Bool) => xs[i]?) bits
    simp only [List.getElem?_map, Array.getElem?_toList, atI, Option.map_some, known] at cell
    cases found : p.decl.slots[i]? with
    | none => simp [found] at cell
    | some slot =>
      simp [found] at cell
      exact (entry_slot p args arity inputs byteInputs locals found).trans (Option.some.inj (cell.symm.trans known))

/-- At a merge, a successor can forget a definite fact. Every fact it retains
    must already hold on the incoming edge. -/
def Refines (incoming successor : Check.Live) : Prop :=
  successor.size = incoming.size ∧ ∀ (i : Fin successor.size) (b : Bool),
    successor[i].present = some b → incoming[i.val]!.present = some b

instance (incoming successor : Check.Live) : Decidable (Refines incoming successor) := by
  unfold Refines
  infer_instance

theorem Realizes.weaken (h : Realizes incoming slots) (edge : Refines incoming successor) :
    Realizes successor slots := by
  refine ⟨edge.1.trans h.size_eq, ?_⟩
  intro i state found b known
  by_cases inside : i < successor.size
  · have old : i < incoming.size := edge.1 ▸ inside
    rw [getElem?_pos successor i inside] at found
    cases found
    have kept := edge.2 ⟨i,inside⟩ b known
    rw [getElem!_pos incoming i old] at kept
    exact h.present i incoming[i] (getElem?_pos incoming i old) b kept
  · simp [getElem?_neg successor i inside] at found

private theorem compare (h : Realizes s slots) (typed : Check.effect p d s (.cmp cmp a b) = .ok (yes,no))
    (ran : runOp policy slots mem (.cmp cmp a b) = .ok out) :
    Realizes (if out.ok then yes else no) out.slots := by
  have ⟨action, refused⟩ := unchanged typed
  obtain ⟨_,_,action⟩ := Result.bind_ok action
  obtain ⟨_,_,last⟩ := Result.bind_ok action
  have success : yes = s := (Except.ok.inj last).symm
  obtain ⟨x,_,ran⟩ := Result.bind_ok ran
  obtain ⟨y,_,result⟩ := Result.bind_ok ran
  cases result
  simp only [success, refused, ite_self]
  exact h

/-- The instruction family covered by this preservation argument. -/
inductive Transfer : Op → Prop where
  | alloc : Transfer (.alloc i n)
  | move : Transfer (.move i j)
  | drop : Transfer (.drop i)
  | compare : Transfer (.cmp cmp a b)

private theorem Transfer.preserve (opKind : Transfer op) (before : Realizes s slots)
    (typed : Check.effect p d s op = .ok (good,bad)) (ran : runOp policy slots mem op = .ok out) :
    Realizes (if out.ok then good else bad) out.slots ∧ (out.ok = true ∨ op.canTakeFailure = true) := by
  cases opKind with
  | alloc => exact ⟨FrameOccupancy.alloc before typed ran, Or.inr rfl⟩
  | compare => exact ⟨FrameOccupancy.compare before typed ran, Or.inr rfl⟩
  | move =>
    refine ⟨FrameOccupancy.move before typed ran, Or.inl ?_⟩
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    rfl
  | drop =>
    refine ⟨FrameOccupancy.drop before typed ran, Or.inl ?_⟩
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    rfl

/-- The certificate uses the compiler's actual entry, instruction and return
    checks. States indexed by PC may forget information at joins. -/
structure Body (source : Program) (proc : CheckedProc) (states : Nat → Check.Live) : Prop where
  declarations : Check.checkSlotDeclarations source proc.decl = .ok ()
  entry : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) = .ok (states 0)
  jump : ∀ pc dst, proc.code[pc]? = some (.jump dst) → Refines (states pc) (states dst)
  instruction : ∀ pc op yes no, proc.code[pc]? = some (.step op yes no) →
    Transfer op ∧ ∃ good bad, Check.effect source proc.decl (states pc) op = .ok (good,bad) ∧
      Refines good (states yes) ∧ (op.canTakeFailure = true → Refines bad (states no))
  ret : ∀ pc ok, proc.code[pc]? = some (.ret ok) → Check.checkReturn proc.decl (states pc) ok = .ok ()

theorem history (path : History program policy proc start pc slots) (body : Body source proc states)
    (entered : Realizes (states 0) start) : Realizes (states pc) slots := by
  induction path with
  | entry => exact entered
  | jump prior site ih => exact (ih body entered).weaken (body.jump _ _ site)
  | op prior site ran ih =>
    obtain ⟨supported,good,bad,typed,yes,no⟩ := body.instruction _ _ _ _ site
    obtain ⟨after,possible⟩ := supported.preserve (ih body entered) typed ran
    split at after <;> rename_i edge
    · simpa only [edge, if_true] using after.weaken yes
    · simpa only [if_neg edge] using after.weaken (no (possible.resolve_left edge))
  | windowRefused prior site refused ih => cases (body.instruction _ _ _ _ site).1
  | call prior site prepared found inside exit ih outer => cases (body.instruction _ _ _ _ site).1

/-- On either ordinary exit of the actual machine, a declared non-scalar
    non-literal local is physically empty and carries no selected inventory. -/
theorem returned_local {j : Nat} {slot : Slot} {proc : CheckedProc}
    (body : Body source proc states) (arity : args.size = proc.decl.args.length)
    (inputs : ∀ (i : Nat) (s : Slot), proc.decl.args[i]? = some s → args[i]?.join.isSome = s.live)
    (byteInputs : ByteInputs proc.decl args)
    (done : Machine.exec program policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,final))
    (declared : proc.decl.locals[j]? = some slot) (ordinary : slot.ty.isRegister = false)
    (literal : slot.byteSource.isSome = false) :
    slots[proc.decl.args.length + j]?.join = none ∧
      ∀ select : Destruction.Inventory → Prop, ¬CallInventory.Carries select slots (proc.decl.args.length + j) := by
  obtain ⟨pc,path,site⟩ := history_of_exec done
  have realized := history path body (entry proc args body.entry arity inputs byteInputs body.declarations)
  have accepted := body.ret pc ok site
  refine ⟨realized.absent (Check.ReturnAdmission.local_vacant _ _ _ accepted declared ordinary literal), ?_⟩
  intro select
  exact ReturnInventory.local_not_carried _ _ _ select accepted declared ordinary literal
    (fun _ vacant => realized.absent vacant)

end Vive.Core.Reference.FrameOccupancy
