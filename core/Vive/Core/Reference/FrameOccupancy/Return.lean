import Vive.Core.Range.Restoration
import Vive.Core.Reference.FrameOccupancy

/-! Physical results of a certified procedure on return to its caller. -/
namespace Vive.Core.Reference.FrameOccupancy
open Check Reference

private theorem formal_at_return {j : Nat} {arg : Slot}
    (body : Body source proc states) (arity : args.size = proc.decl.args.length)
    (inputs : ∀ (i : Nat) (s : Slot), proc.decl.args[i]? = some s → args[i]?.join.isSome = s.live)
    (byteInputs : ByteInputs proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots)
    (site : proc.code[pc]? = some (.ret ok)) (formal : proc.decl.args[j]? = some arg) :
    slots[j]?.join.isSome = proc.decl.liveOnExit ok arg := by
  have seen := history path body (entry proc args body.entry arity inputs byteInputs body.declarations)
  have present := Check.ReturnAdmission.formal_present _ _ _ (body.ret pc ok site) formal
  have bound : j < proc.decl.args.length := (List.getElem?_eq_some_iff.mp formal).1
  have liveSize := seen.size_eq.trans path.frame_size
  simp [entrySlots,arity] at liveSize
  have inside : j < (states pc).size := by omega
  apply seen.present j (states pc)[j]! _ _ present
  rw [getElem?_pos (states pc) j inside, getElem!_pos (states pc) j inside]

/-- An argument's physical occupancy on either exit equals its declared result. -/
theorem returned_formal {j : Nat} {arg : Slot}
    (body : Body source proc states) (arity : args.size = proc.decl.args.length)
    (inputs : ∀ (i : Nat) (s : Slot), proc.decl.args[i]? = some s → args[i]?.join.isSome = s.live)
    (byteInputs : ByteInputs proc.decl args)
    (done : Machine.exec program policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,final))
    (formal : proc.decl.args[j]? = some arg) :
    slots[j]?.join.isSome = proc.decl.liveOnExit ok arg := by
  obtain ⟨pc,path,site⟩ := history_of_exec done
  exact formal_at_return body arity inputs byteInputs path site formal

/-- At an actual return step, the last formal for an unprojected caller slot
    supplies its declared occupancy. Every unpassed caller slot keeps its value. -/
theorem resumed_formal {arg : Slot} (saved : Machine.Continuation) (rest : List Machine.Continuation)
    (body : Body source proc states) (arity : args.size = proc.decl.args.length)
    (inputs : ∀ (i : Nat) (s : Slot), proc.decl.args[i]? = some s → args[i]?.join.isSome = s.live)
    (byteInputs : ByteInputs proc.decl args)
    (path : History program policy proc (entrySlots proc args) pc slots)
    (site : proc.code[pc]? = some (.ret ok)) (actual : Nat) (front later : List Nat)
    (passed : saved.args = front ++ actual :: later) (last : actual ∉ later)
    (inside : actual < saved.caller.slots.size) (formal : proc.decl.args[front.length]? = some arg)
    (plain : ∀ parent ∈ saved.parents, parent.1 ≠ front.length) :
    ∃ resumed, Machine.advance program policy ⟨proc,pc,slots⟩ (saved :: rest) mem = .ok (.next resumed rest mem) ∧
      resumed.pc = (if ok then saved.yes else saved.no) ∧
      resumed.slots[actual]?.join = slots[front.length]?.join ∧
      resumed.slots[actual]?.join.isSome = proc.decl.liveOnExit ok arg ∧
      ∀ i, i ∉ saved.args → resumed.slots[i]? = saved.caller.slots[i]? := by
  let values := restoreParents saved.parents slots
  let out := restoreArgs saved.caller.slots saved.args values
  have restored : out[actual]?.join = slots[front.length]?.join := by
    have moved := Range.restore_last_actual saved.caller.slots values front later actual inside last
    have caller := (congrArg Option.join moved).trans (CallInventory.value_eq_join values front.length)
    have plainSlot := congrArg Option.join (Reference.restoreParents_other saved.parents slots plain)
    dsimp only [out]
    rw [passed, caller, plainSlot]
  refine ⟨{ saved.caller with pc := if ok then saved.yes else saved.no, slots := out }, ?_, rfl, restored, ?_, ?_⟩
  · simp [Machine.advance,site,out,values,pure,Except.pure]
  · change out[actual]?.join.isSome = _
    rw [restored]
    exact formal_at_return body arity inputs byteInputs path site formal
  · intro i unpassed
    exact Range.restore_unpassed saved.caller.slots values saved.args i unpassed

end Vive.Core.Reference.FrameOccupancy
