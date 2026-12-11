-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Span
import Vive.Core.Reference.Destruction.Unwind

/-! Execute a checked call on the caller's stack. -/
namespace Vive.Core.Reference.Machine

/-- A terminating run takes at least one step and at most its fuel.
    Appending an outer stack lifts the same instructions up to the
    return to that stack or the fault that unwinds it. -/
theorem Span.completed (done : exec p policy fuel f ks m = .ok (outcome,after))
    (outer : List Continuation) :
    ∃ n < fuel, Span p policy (n+1) (.next f (ks ++ outer) m)
      (stacked outer (.stop outcome after)) := by
  induction fuel generalizing f ks m with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨step,ran,rest⟩ := Result.bind_ok done
    have lifted := advance_stack p policy f ks m outer
    rw [ran] at lifted
    cases step with
    | stop out state =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj rest)
      exact ⟨0,by omega,.next lifted .nil⟩
    | next g ps mid =>
      obtain ⟨n,bound,path⟩ := ih rest
      exact ⟨n+1,by omega,.next lifted path⟩

/-- Successful preflight transfers the projected inputs and saves their parents. -/
theorem advance_call (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall f.slots args windows = .ok (some (values,parents)))
    (resolved : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false) :
    advance p policy f ks m = .ok (.next (frame callee values) (f.save args parents yes no :: ks) m) := by
  simp [advance,site,prepared,resolved,ordinary,bind,Except.bind,pure,Except.pure]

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
      let suspended := saved.caller :: stack.map (·.caller)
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
