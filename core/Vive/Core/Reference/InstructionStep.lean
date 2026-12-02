-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine

namespace Vive.Core.Reference
open Machine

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
        | k :: rest => .next { k.caller with
            pc := if ok then k.yes else k.no
            slots := restoreArgs k.caller.slots k.args (restoreParents k.parents f.slots) } rest m)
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
        (.next (frame callee actual) (⟨{f with slots := moveArgs f.slots args},args,parents,yes,no⟩ :: stack) m)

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
      have ordinary : (do
            let e ← runOp policy f.slots m op
            pure (Next.next {f with pc := if e.ok then yes else no, slots := e.slots} stack e.mem)) =
              .ok out → InstructionStep p policy f stack m out := by
        intro step
        obtain ⟨e,raw,done⟩ := Result.bind_ok step
        cases done
        exact .op found raw
      cases op <;> try exact ordinary (by simpa [advance,found] using ran)
      case call name types args windows =>
        cases prepared : prepareCall f.slots args windows with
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

end Vive.Core.Reference
