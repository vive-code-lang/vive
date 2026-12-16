-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Span
import Vive.Core.Reference.Destruction.Unwind

/-! Execute a checked call on the caller's stack. -/
namespace Vive.Core.Reference.Machine

/-- Lifting keeps the number of instructions, including the return
    to the enclosing stack or the fault that unwinds it. -/
theorem Span.on_stack (path : Span p policy n x y) (outer : List Continuation) :
    Span p policy n (stacked outer x) (stacked outer y) := by
  induction path with
  | nil => exact .nil
  | next edge _ ih => exact .next (by rw [advance_stack,edge]; rfl) ih

/-- Split a completed execution at the first stop of the inner stack.
    If the stop resumes an outer caller, it receives exactly the
    instruction budget left after the inner span. -/
theorem Span.separate (done : exec p policy fuel f (ks ++ outer) m = .ok result) :
    ∃ n < fuel, ∃ out after, Span p policy (n+1) (.next f ks m) (.stop out after) ∧
      match stacked outer (.stop out after) with
      | .next g tail mem => exec p policy (fuel - (n+1)) g tail mem = .ok result
      | .stop reason final => (reason,final) = result := by
  induction fuel generalizing f ks m with
  | zero => contradiction
  | succ fuel ih =>
    rw [exec,advance_stack] at done
    cases ran : advance p policy f ks m <;> simp only [ran,Except.map,bind,Except.bind] at done
    · contradiction
    rename_i step
    cases step with
    | stop out after =>
      refine ⟨0,by omega,out,after,.next ran .nil,?_⟩
      cases stop : stacked outer (.stop out after) with
      | stop => rw [stop] at done; exact Except.ok.inj done
      | next => rw [stop] at done; exact done
    | next g ps mem =>
      obtain ⟨n,lt,out,after,path,rest⟩ := ih done
      refine ⟨n+1,by omega,out,after,.next ran path,?_⟩
      rw [Nat.succ_sub_succ_eq_sub]
      exact rest

/-- A terminating run takes at least one step and at most its fuel. -/
theorem Span.completed (done : exec p policy fuel f ks m = .ok (outcome,after))
    (outer : List Continuation) :
    ∃ n < fuel, Span p policy (n+1) (.next f (ks ++ outer) m)
      (stacked outer (.stop outcome after)) := by
  have run : exec p policy fuel f (ks ++ []) m = .ok (outcome,after) := by simpa using done
  obtain ⟨n,lt,out,_,path,stop⟩ := Span.separate run
  cases out <;> cases stop <;> exact ⟨n,lt,path.on_stack outer⟩

/-- A complete callee run resumes its saved caller with the remaining fuel
    or releases the suspended frames in order, preserving the fault. -/
def CallExecution (program : Checked) (policy : RunPolicy) (caller : Frame)
    (saved : Continuation) (stack : List Continuation) (fuel : Nat)
    (mem : Memory) (outcome : Stop) (after : Memory) : Prop :=
  match outcome with
  | .returned ok slots => ∃ unused < fuel, ∀ extra,
      exec program policy (fuel + 1 + extra) caller stack mem =
        exec program policy (unused + extra) (saved.resume ok slots) stack after
  | .fault why =>
      let suspended := saved.unwinding :: stack.map (·.unwinding)
      exec program policy (fuel + 1) caller stack mem = .ok (.fault why,
        (Destruction.unwindValues suspended).foldl (fun state value => release value state) after)

/-- A call whose windows passed preflight invokes the selected callee
    on the projected values. Both exits restore the original parent
    descriptors in the caller, even for overlapping read-only views. -/
theorem prepared_call_exec (caller : Frame)
    (site : caller.proc.code[caller.pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall caller.slots args windows = .ok (some (values,parents)))
    (resolved : findProc program name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (done : exec program policy fuel (frame callee values) [] mem = .ok (outcome,after))
    (stack : List Continuation) :
    CallExecution program policy caller (caller.save args parents yes no) stack fuel mem outcome after := by
  let saved := caller.save args parents yes no
  obtain ⟨n,lt,path⟩ := Span.completed done (saved :: stack)
  have run := Span.next (advance_call site prepared resolved ordinary) path
  cases outcome with
  | returned ok slots =>
    refine ⟨fuel - (n+1),by omega,fun extra => ?_⟩
    rw [show fuel+1+extra = (n+1+1)+(fuel-(n+1)+extra) by omega]
    exact Span.exec_eq run
  | fault why =>
    have halted := Span.exec_stop run (show n+1+1 ≤ fuel+1 by omega)
    rw [Destruction.unwind_in_order] at halted
    exact halted

end Vive.Core.Reference.Machine
