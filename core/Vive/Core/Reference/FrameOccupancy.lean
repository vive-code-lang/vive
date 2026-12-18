-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Entry
import Vive.Core.Reference.ReturnInventory
import Vive.Core.Check.Effects
import Vive.Core.ReferenceHistory

/-! Relate the ownership checker to physical frames during resource transfers. -/
namespace Vive.Core.Reference.FrameOccupancy
open Check Reference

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
  slotEffects at ran
  obtain ⟨_,_,final⟩ := Result.bind_ok ran
  exact ⟨(Except.ok.inj final).symm, rest⟩

private theorem checked_alloc (admitted : Check.effect p d s (.alloc i arg) = .ok (yes,no)) :
    yes = s.set! i .live ∧ no = s := by
  have ⟨ran,rest⟩ := unchanged admitted
  slotEffects at ran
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
  cases root : (Check.slotAt d dst).origins with
  | none =>
    simp only [root] at ran
    exact ⟨.live, rfl, (Except.ok.inj ran).symm⟩
  | some named =>
    simp only [root] at ran
    obtain ⟨origins,_,ran⟩ := Result.bind_ok ran
    refine ⟨.loan origins,rfl,?_⟩
    cases origins <;> obtain ⟨_,_,final⟩ := Result.bind_ok ran <;> exact (Except.ok.inj final).symm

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

private theorem compare (h : Realizes s slots) (typed : Check.effect p d s (.cmp cmp a b) = .ok (yes,no))
    (ran : runOp policy slots mem (.cmp cmp a b) = .ok out) :
    Realizes (if out.ok then yes else no) out.slots := by
  have ⟨action, refused⟩ := unchanged typed
  slotEffects at action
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
    (declared : proc.decl.locals[j]? = some slot) (ordinary : slot.canForget = false)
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
