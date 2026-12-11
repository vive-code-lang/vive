import Vive.Core.Reference.ParallelReturn
import Vive.Core.Reference.Destruction.Unwind

/-! Complete reference worker executions under the continuation saved by a checked join. -/
namespace Vive.Core.Reference.ParallelReturn
open Machine

abbrev resumeCaller (saved : Continuation) (ok : Bool) (returned : Slots) : Frame :=
  { saved.caller with
    pc := if ok then saved.yes else saved.no
    slots := restoreArgs saved.caller.slots saved.args (restoreParents saved.parents returned) }

abbrev unwind (stack : List Continuation) (mem : Memory) : Memory :=
  (Destruction.unwindValues (stack.map (·.caller))).foldl (fun m value => release value m) mem

abbrev withCaller (saved : Continuation) (tail : List Continuation) : Next → Next
  | .next g stack mem => .next g (stack ++ saved :: tail) mem
  | .stop (.returned ok slots) mem => .next (resumeCaller saved ok slots) tail mem
  | .stop (.fault why) mem => .stop (.fault why) (unwind (saved :: tail) mem)

/-- A saved caller affects the step that returns into it, or a fault
    that unwinds it. Other instructions append the caller to the stack. -/
theorem advance_with_caller (p : Checked) (policy : RunPolicy) (f : Frame) (stack : List Continuation)
    (mem : Memory) (saved : Continuation) (tail : List Continuation) :
    advance p policy f (stack ++ saved :: tail) mem =
      (advance p policy f stack mem).map (withCaller saved tail) := by
  cases found : f.proc.code[f.pc]? with
  | none => simp [advance,found,throw,Except.map]; rfl
  | some instr =>
    cases instr with
    | fault =>
      conv => rhs; simp only [advance,found,pure,Except.pure,Except.map,withCaller]
      exact Destruction.fault_with_callers _ _ _ stack (saved :: tail) mem found
        (by simp [advance,found,pure,Except.pure])
    | jump dst => simp [advance,found,pure,Except.pure,Except.map,withCaller]
    | ret ok => cases stack <;> simp [advance,found,pure,Except.pure,Except.map,withCaller,resumeCaller]
    | step op yes no =>
      let direct (stack : List Continuation) (ins : Op) : Result Next := do
        let e ← runOp policy f.slots mem ins
        return .next {f with pc := if e.ok then yes else no, slots := e.slots} stack e.mem
      have same (ins : Op) : direct (stack ++ saved :: tail) ins =
          (direct stack ins).map (withCaller saved tail) := by
        unfold direct
        cases runOp policy f.slots mem ins <;> rfl
      simp only [advance,found]
      cases op <;> try {exact same _}
      case call name types args windows =>
        cases prep : prepareCall f.slots args windows with
        | error msg => simp [prep,bind,Except.bind,Except.map]
        | ok result =>
          cases result with
          | none => simp [prep,bind,Except.bind,pure,Except.pure,Except.map,withCaller]
          | some pair =>
            obtain ⟨values,parents⟩ := pair
            cases look : findProc p name with
            | error msg => simp [prep,look,bind,Except.bind,Except.map]
            | ok callee =>
              by_cases foreign : callee.decl.nativeLeaf.isSome <;>
                simp [prep,look,foreign,throw,pure,Except.pure,bind,Except.bind,Except.map,withCaller] <;> rfl

/-- Embed a complete standalone execution under a saved caller. A return
    resumes it with the unused fuel. A fault unwinds the additional stack. -/
private theorem exec_with_caller (p : Checked) (policy : RunPolicy) (fuel : Nat) (f : Frame)
    (localStack : List Continuation) (mem : Memory) (outcome : Stop) (after : Memory)
    (done : exec p policy fuel f localStack mem = .ok (outcome, after))
    (saved : Continuation) (tail : List Continuation) :
    match outcome with
    | .returned ok slots => ∃ unused < fuel, ∀ extra,
        exec p policy (fuel + extra) f (localStack ++ saved :: tail) mem =
          exec p policy (unused + extra) (resumeCaller saved ok slots) tail after
    | .fault why => exec p policy fuel f (localStack ++ saved :: tail) mem =
        .ok (.fault why, unwind (saved :: tail) after) := by
  induction fuel generalizing f localStack mem with
  | zero => simp [exec,throw] at done
  | succ fuel ih =>
    cases step : advance p policy f localStack mem with
    | error => simp [exec,step,bind,Except.bind] at done
    | ok n =>
      have lifted := advance_with_caller p policy f localStack mem saved tail
      simp only [step,Except.map] at lifted
      cases n with
      | stop reason final =>
        simp [exec,step,bind,Except.bind,pure,Except.pure] at done
        obtain ⟨rfl,rfl⟩ := done
        cases reason with
        | fault => simp [exec,lifted,withCaller,bind,Except.bind,pure,Except.pure]
        | returned tag slots =>
          exact ⟨fuel,Nat.lt_succ_self _,fun extra => by simp [Nat.succ_add,exec,lifted,withCaller,bind,Except.bind]⟩
      | next g stack m =>
        have later : exec p policy fuel g stack m = .ok (outcome,after) := by
          simpa [exec,step,bind,Except.bind] using done
        have continued := ih g stack m later
        cases outcome with
        | fault => simpa [exec,lifted,withCaller,bind,Except.bind] using continued
        | returned tag slots =>
          obtain ⟨unused,bound,run⟩ := continued
          exact ⟨unused,Nat.lt_trans bound (Nat.lt_succ_self _),fun extra => by
            simpa [Nat.succ_add,exec,lifted,withCaller,bind,Except.bind] using run extra⟩

/-- Execute a checked worker in its caller, with the same result and memory as
    its separate run. An ordinary return resumes the caller. A modeled fault
    releases the suspended frames and preserves its original diagnostic. -/
def WorkerExecution (program : Checked) (policy : RunPolicy) (caller : Frame)
    (arm : Parallel.Arm) (yes no : Nat) : Prop :=
  ∀ (callee : CheckedProc), findProc program arm.name = .ok callee →
    callee.decl.nativeLeaf.isSome = false →
    ∀ (fuel : Nat) (mem : Memory) (outcome : Stop) (after : Memory),
      exec program policy fuel (frame callee ((arm.slots.map fun i => caller.slots[i]!).toArray)) [] mem =
        .ok (outcome, after) →
      ∀ (stack : List Continuation), match outcome with
      | .returned ok returned => ∃ unused < fuel, ∀ extra,
        exec program policy (fuel + 1 + extra) caller stack mem =
          exec program policy (unused + extra) { caller with
            pc := if ok then yes else no
            slots := restoreArgs (moveArgs caller.slots arm.slots) arm.slots returned } stack after
      | .fault why =>
        let suspended := {caller with slots := moveArgs caller.slots arm.slots} :: stack.map (·.caller)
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
    match outcome with
    | .returned ok returned => ∃ unused < fuel, ∀ extra,
        exec program policy (fuel+1+extra) caller stack mem =
          exec program policy (unused+extra) { caller with
            pc := if ok then yes else no
            slots := restoreArgs (moveArgs caller.slots args) args (restoreParents parents returned) } stack after
    | .fault why =>
      let suspended := {caller with slots := moveArgs caller.slots args} :: stack.map (·.caller)
      exec program policy (fuel+1) caller stack mem = .ok (.fault why,
        (Destruction.unwindValues suspended).foldl (fun state value => release value state) after) := by
  let saved : Continuation := ⟨{caller with slots := moveArgs caller.slots args},args,parents,yes,no⟩
  have start : advance program policy caller stack mem = .ok (.next (frame callee values) (saved :: stack) mem) := by
    simp [advance,site,prepared,resolved,ordinary,saved,bind,Except.bind,pure,Except.pure]
  have complete := exec_with_caller program policy fuel _ [] mem outcome after done saved stack
  cases outcome with
  | returned tag slots =>
    obtain ⟨unused,bound,resume⟩ := complete
    refine ⟨unused,bound,fun extra => ?_⟩
    simpa [Nat.succ_add,exec,start,saved,resumeCaller,bind,Except.bind] using resume extra
  | fault why => simpa [exec,start,saved,unwind,bind,Except.bind] using complete

/-- A whole-argument call embeds the complete ordinary callee execution in the caller. -/
theorem whole_argument_call_exec (caller : Frame)
    (call : caller.proc.code[caller.pc]? = some (.step (.call arm.name types arm.slots []) yes no)) :
    WorkerExecution program policy caller arm yes no := by
  intro callee resolved ordinary fuel mem outcome after done stack
  have ran := prepared_call_exec caller call (prepare_empty ..) resolved ordinary done stack
  cases outcome <;> exact ran

/-- A checked fork supplies each call and its real success and refusal continuations. -/
theorem site_worker_exec (caller : Frame) (admitted : Parallel.site caller.proc gate = .ok site) :
    WorkerExecution program policy {caller with pc := site.leftPC} site.left site.rightYes site.rightNo ∧
    WorkerExecution program policy {caller with pc := site.rightYes} site.right site.both site.leftOnly ∧
    WorkerExecution program policy {caller with pc := site.rightNo} site.right site.rightOnly site.neither := by
  obtain ⟨_,_,⟨_,left⟩,⟨_,rightYes,rightNo⟩⟩ := site_calls _ _ _ admitted
  exact ⟨whole_argument_call_exec _ left, whole_argument_call_exec _ rightYes, whole_argument_call_exec _ rightNo⟩

end Vive.Core.Reference.ParallelReturn
