-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine

/-! A call tree for ordinary Reference returns. Unlike an intraprocedural
history, it threads the same memory through every instruction and callee. -/
namespace Vive.Compiler.Correspondence
open Core Reference Reference.Machine

inductive Run (p : Checked) (policy : RunPolicy) :
    CheckedProc → Nat → Slots → Memory → Bool → Slots → Memory → Prop where
  | returned (fetch : q.code[pc]? = some (.ret ok)) : Run p policy q pc s m ok s m
  | jump (fetch : q.code[pc]? = some (.jump dst))
      (tail : Run p policy q dst s m ok r final) : Run p policy q pc s m ok r final
  | op (fetch : q.code[pc]? = some (.step op yes no))
      (ran : runOp policy s m op = .ok e)
      (tail : Run p policy q (if e.ok then yes else no) e.slots e.mem ok r final) :
      Run p policy q pc s m ok r final
  | refused (fetch : q.code[pc]? = some (.step (.call name types args windows) yes no))
      (pre : prepareCall s args windows = .ok none)
      (tail : Run p policy q no s m ok r final) : Run p policy q pc s m ok r final
  | call (fetch : q.code[pc]? = some (.step (.call name types args windows) yes no))
      (pre : prepareCall s args windows = .ok (some (inputs,parents)))
      (target : findProc p name = .ok callee) (local_ : callee.decl.nativeLeaf.isNone = true)
      (body : Run p policy callee 0 (entrySlots callee inputs) m answer returned after)
      (tail : Run p policy q (if answer then yes else no)
        (restoreArgs (moveArgs s args) args (restoreParents parents returned)) after ok r final) :
      Run p policy q pc s m ok r final

private inductive Resume (p : Checked) (policy : RunPolicy) :
    List Continuation → Bool → Slots → Memory → Bool → Slots → Memory → Prop where
  | nil : Resume p policy [] ok s m ok s m
  | cons (tail : Run p policy k.caller.proc (if answer then k.yes else k.no)
        (restoreArgs k.caller.slots k.args (restoreParents k.parents returned)) after ok s m)
      (rest : Resume p policy stack ok s m done out final) :
      Resume p policy (k::stack) answer returned after done out final

private def Completion (p : Checked) (policy : RunPolicy) (f : Frame) (stack : List Continuation)
    (mem : Memory) (ok : Bool) (s : Slots) (m : Memory) :=
  ∃ a b c, Run p policy f.proc f.pc f.slots mem a b c ∧ Resume p policy stack a b c ok s m

private theorem completion
    (done : exec p policy fuel f stack mem = .ok (.returned ok out,final)) :
    Completion p policy f stack mem ok out final := by
  induction fuel generalizing f stack mem with
  | zero => simp [exec,throw] at done
  | succ fuel ih =>
    obtain ⟨next,step,done⟩ := Result.bind_ok done
    have follow {g ks m} (h : next = .next g ks m) : Completion p policy g ks m ok out final := by
      subst next
      exact ih done
    cases fetch : f.proc.code[f.pc]? with
    | none => simp [advance,fetch,throw] at step
    | some instr =>
      cases instr with
      | fault =>
        simp [advance,fetch,pure,Except.pure] at step
        subst next
        simp [pure,Except.pure] at done
      | jump dst =>
        simp [advance,fetch,pure,Except.pure] at step
        obtain ⟨_,_,_,tail,rest⟩ := follow step.symm
        exact ⟨_,_,_,.jump fetch tail,rest⟩
      | ret answer =>
        cases stack with
        | nil =>
          simp [advance,fetch,pure,Except.pure] at step
          subst next
          simp [pure,Except.pure] at done
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := done
          exact ⟨_,_,_,.returned fetch,.nil⟩
        | cons k ks =>
          simp [advance,fetch,pure,Except.pure] at step
          obtain ⟨_,_,_,tail,rest⟩ := follow step.symm
          exact ⟨_,_,_,.returned fetch,.cons tail rest⟩
      | step op yes no =>
        have ordinary : (do
            let e ← runOp policy f.slots mem op
            return Next.next ⟨f.proc,if e.ok then yes else no,e.slots⟩ stack e.mem) = .ok next →
            Completion p policy f stack mem ok out final := by
          intro h
          obtain ⟨e,ran,advanced⟩ := Result.bind_ok h
          obtain ⟨_,_,_,tail,rest⟩ := follow (Except.ok.inj advanced).symm
          exact ⟨_,_,_,.op fetch ran tail,rest⟩
        cases op <;> try exact ordinary (by simpa [advance,fetch] using step)
        case call n ts args windows =>
          simp only [advance,fetch] at step
          obtain ⟨pre,prepared,resumed⟩ := Result.bind_ok step
          cases pre with
          | none =>
            cases resumed
            obtain ⟨_,_,_,tail,rest⟩ := follow rfl
            exact ⟨_,_,_,.refused fetch prepared tail,rest⟩
          | some pair =>
            obtain ⟨vals,parents⟩ := pair
            obtain ⟨q,found,entered⟩ := Result.bind_ok resumed
            by_cases foreign : q.decl.nativeLeaf.isSome
            · simp [bind,Except.bind,foreign,throw] at entered
            · simp [bind,Except.bind,foreign,pure,Except.pure] at entered
              obtain ⟨_,_,_,body,caller⟩ := follow entered.symm
              cases caller with
              | cons tail rest =>
                have local_ : q.decl.nativeLeaf.isNone = true := by simpa using foreign
                exact ⟨_,_,_,.call fetch prepared found local_ body tail,rest⟩

theorem Run.of_exec
    (done : exec p policy fuel (frame q args) [] mem = .ok (.returned ok out,final)) :
    Run p policy q 0 (entrySlots q args) mem ok out final := by
  obtain ⟨_,_,_,run,resume⟩ := completion done
  cases resume
  exact run

end Vive.Compiler.Correspondence
