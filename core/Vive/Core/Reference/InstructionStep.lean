-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine

namespace Vive.Core.Reference
open Machine

theorem Machine.call_or_primitive (op : Op) :
    (∃ name types args windows, op = .call name types args windows) ∨
    (∀ name types args windows, op ≠ .call name types args windows) := by
  by_cases call : ∃ name types args windows, op = .call name types args windows
  · exact .inl call
  · exact .inr (fun _ _ _ _ eq => call ⟨_,_,_,_,eq⟩)

/-- Successful preflight transfers the projected inputs and saves their parents. -/
theorem Machine.advance_call (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prepared : prepareCall f.slots args windows = .ok (some (values,parents)))
    (resolved : findProc p name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false) :
    advance p policy f ks m = .ok (.next (frame callee values) (f.save args parents yes no :: ks) m) := by
  simp [advance,site,prepared,resolved,ordinary,bind,Except.bind,pure,Except.pure]

/-- Non-call steps run the primitive operation without changing the continuation stack. -/
theorem Machine.advance_primitive (site : f.proc.code[f.pc]? = some (.step op yes no))
    (ordinary : ∀ name types args windows, op ≠ .call name types args windows) :
    advance p policy f stack m = (do
      let e ← runOp policy f.slots m op
      return .next ⟨f.proc,if e.ok then yes else no,e.slots⟩ stack e.mem) := by
  simp only [advance,site]
  rfl

/-- Successful primitive execution already excludes calls, which advance through a separate frame. -/
theorem Machine.advance_of_runOp (site : q.code[pc]? = some (.step op yes no))
    (ran : runOp policy s m op = .ok e) :
    advance p policy ⟨q,pc,s⟩ stack m = .ok (.next ⟨q,if e.ok then yes else no,e.slots⟩ stack e.mem) := by
  have ordinary : ∀ name types args windows, op ≠ .call name types args windows := by
    rintro _ _ _ _ rfl
    contradiction
  rw [advance_primitive (f := ⟨q,pc,s⟩) site ordinary,ran]
  rfl

/-- The control-flow observations of an ordinary instruction. The two
    histories share this case split over the interpreter, including its
    continuation layout and checked window preflight. -/
inductive InstructionStep (p : Checked) (policy : RunPolicy) (f : Frame)
    (stack : List Continuation) (m : Memory) : Next → Prop where
  | fault (site : f.proc.code[f.pc]? = some .fault) :
      InstructionStep p policy f stack m (.stop (.fault why) after)
  | jump (site : f.proc.code[f.pc]? = some (.jump dst)) :
      InstructionStep p policy f stack m (.next { f with pc := dst } stack m)
  | ret (site : f.proc.code[f.pc]? = some (.ret ok)) :
      InstructionStep p policy f stack m (match stack with
        | [] => .stop (.returned ok f.slots) m
        | k :: rest => .next (k.resume ok f.slots) rest m)
  | op (site : f.proc.code[f.pc]? = some (.step op yes no)) (raw : runOp policy f.slots m op = .ok out) :
      InstructionStep p policy f stack m
        (.next { f with pc := if out.ok then yes else no, slots := out.slots } stack out.mem)
  | refused (site : f.proc.code[f.pc]? = some (.step (.call name types args (w :: ws)) yes no))
      (refused : prepareCall f.slots args (w :: ws) = .ok none) :
      InstructionStep p policy f stack m (.next { f with pc := no } stack m)
  | call (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
      (prepared : prepareCall f.slots args windows = .ok (some (actual,parents)))
      (found : p.procs.find? (·.decl.name == name) = some callee)
      (ordinary : callee.decl.nativeLeaf.isSome = false) :
      InstructionStep p policy f stack m
        (.next (frame callee actual) (f.save args parents yes no :: stack) m)

theorem InstructionStep.observed (ran : advance p policy f stack m = .ok out) :
    InstructionStep p policy f stack m out := by
  cases found : f.proc.code[f.pc]? with
  | none => simp [advance,found,throw] at ran
  | some instr =>
    cases instr with
    | fault =>
      simp [advance,found,pure,Except.pure] at ran
      subst out
      exact .fault found
    | jump dst =>
      simp [advance,found,pure,Except.pure] at ran
      subst out
      exact .jump found
    | ret ok =>
      cases stack <;> simp [advance,found,pure,Except.pure] at ran <;> subst out <;>
        exact .ret found
    | step op yes no =>
      rcases call_or_primitive op with ⟨name,types,args,windows,rfl⟩ | ordinary
      · cases prepared : prepareCall f.slots args windows with
        | error => simp [advance,found,prepared,bind,Except.bind] at ran
        | ok result =>
          cases result with
          | none =>
            simp [advance,found,prepared,bind,Except.bind,pure,Except.pure] at ran
            subst out
            cases windows with
            | nil => simp [prepare_empty] at prepared
            | cons w ws => exact .refused found prepared
          | some pair =>
            obtain ⟨values,parents⟩ := pair
            cases resolved : p.procs.find? (·.decl.name == name) with
            | none => simp [advance,found,prepared,findProc,resolved,bind,Except.bind,throw] at ran
            | some callee =>
              cases foreign : callee.decl.nativeLeaf.isSome
              · simp [advance,found,prepared,findProc,resolved,foreign,bind,Except.bind,pure,Except.pure] at ran
                subst out
                exact .call found prepared resolved foreign
              · simp [advance,found,prepared,findProc,resolved,foreign,bind,Except.bind,throw] at ran
      · rw [advance_primitive found ordinary] at ran
        obtain ⟨e,raw,done⟩ := Result.bind_ok ran
        cases done
        exact .op found raw

namespace Machine

/-- Transport one transition through the enclosing callers. A root return
    resumes the first caller, and a fault releases the entire outer stack. -/
def stacked (outer : List Continuation) : Next → Next
  | .next f ks m => .next f (ks ++ outer) m
  | .stop (.fault why) m => .stop (.fault why) (unwindStack outer m)
  | .stop (.returned ok s) m =>
    match outer with
    | [] => .stop (.returned ok s) m
    | k::tail => .next (k.resume ok s) tail m

private theorem bind_map (r : Result α) (f g : α → Result Next)
    (h : ∀ a, f a = (g a).map (stacked outer)) :
    (r >>= f) = (r >>= g).map (stacked outer) := by
  cases r with
  | error _ => rfl
  | ok a => exact h a

theorem advance_stack (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation)
    (m : Memory) (tail : List Continuation) :
    advance p policy f (ks ++ tail) m = (advance p policy f ks m).map (stacked tail) := by
  unfold advance
  split <;> try rfl
  split <;> try rfl
  · simp only [unwindStack,List.foldl_append]; rfl
  · cases ks <;> cases tail <;> rfl
  · apply bind_map
    rintro (_|⟨values,parents⟩)
    · rfl
    · apply bind_map
      intro callee
      split <;> rfl
  · apply bind_map
    intro value
    rfl

end Machine
end Vive.Core.Reference
