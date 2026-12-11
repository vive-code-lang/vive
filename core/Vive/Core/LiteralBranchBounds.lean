import Vive.Core.Optimize.LiteralBranches
import Vive.Core.Reference.Machine

namespace Vive.Core.LiteralBranches
open Reference Reference.Machine

private theorem jump_steps (edge : CheckedProc.DirectOrJump proc pc dst) (s : Slots) :
    ∃ steps, steps ≤ 1 ∧ ∀ fuel, exec program policy (steps+fuel) ⟨proc,pc,s⟩ stack m =
      exec program policy fuel ⟨proc,dst,s⟩ stack m := by
  cases edge with
  | stay => exact ⟨0,by decide,fun fuel => by simp⟩
  | jump hit =>
    have go : advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,dst,s⟩ stack m) := by
      simp [advance,hit,pure,Except.pure]
    exact ⟨1,by decide,fun fuel => by rw [Nat.add_comm 1 fuel]; simp only [exec,go,bind,Except.bind]⟩

/-- Unsigned subtraction turns a comparison result into a full-width mask. -/
theorem maskedValue_eq (onTrue onFalse : UInt64) (test : Bool) :
    onFalse ^^^ ((0 - (if test then 1 else 0)) &&& mask onTrue onFalse) =
      (if test then onTrue else onFalse) := by
  cases test
  · change onFalse ^^^ ((0 : UInt64) &&& _) = onFalse
    simp
  · change onFalse ^^^ ((-1 : UInt64) &&& (onTrue ^^^ onFalse)) = onTrue
    rw [UInt64.neg_one_and, UInt64.xor_comm onTrue onFalse, ← UInt64.xor_assoc]
    simp

theorem Arm.exec_steps (arm : Arm proc pc) (s : Slots) :
    ∃ steps, 1 ≤ steps ∧ steps ≤ 2 ∧ ∀ fuel,
      exec program policy (steps+fuel) ⟨proc,pc,s⟩ stack m =
        exec program policy fuel ⟨proc,arm.finish,s.set! arm.dst (some (.word arm.value))⟩ stack m := by
  obtain ⟨next,failed,source,edge⟩ := arm.source
  let t := s.set! arm.dst (some (.word arm.value))
  have write : runOp policy s m (.set arm.dst (.lit arm.value)) = .ok ⟨true,t,m⟩ := rfl
  have go : advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,next,t⟩ stack m) := by
    simp [advance,source,write,bind,pure,Except.bind,Except.pure]
  obtain ⟨n,bound,hop⟩ := jump_steps edge (program := program) (policy := policy) (stack := stack) (m := m) t
  refine ⟨1+n,by omega,by omega,?_⟩
  intro fuel
  rw [Nat.add_assoc,Nat.add_comm 1 (n+fuel)]
  simp only [exec,go,bind,Except.bind]
  exact hop fuel

/-- The original comparison and selected arm produce the same complete
    machine state as one conditional constant assignment at the shared exit.
    Only the path chosen by the source comparison executes. -/
theorem Select.exec_select (choice : Select proc yes no)
    (hit : proc.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (left : readArg s x = .ok u) (right : readArg s y = .ok v) :
    ∃ steps, 2 ≤ steps ∧ steps ≤ 3 ∧ ∀ fuel,
      exec program policy (steps+fuel) ⟨proc,pc,s⟩ stack m =
        exec program policy fuel ⟨proc,choice.onTrue.finish,s.set! choice.onTrue.dst
          (some (.word (if cmp.eval u v then choice.onTrue.value else choice.onFalse.value)))⟩ stack m := by
  have go : advance program policy ⟨proc,pc,s⟩ stack m =
      .ok (.next ⟨proc,if cmp.eval u v then yes else no,s⟩ stack m) := by
    simp [advance,hit,runOp,left,right,bind,pure,Except.bind,Except.pure]
  cases picked : cmp.eval u v with
  | true =>
    obtain ⟨n,lo,hi,arm⟩ := choice.onTrue.exec_steps (program := program) (policy := policy) (stack := stack) (m := m) s
    refine ⟨1+n,by omega,by omega,?_⟩
    intro fuel
    rw [Nat.add_assoc,Nat.add_comm 1 (n+fuel)]
    simpa only [exec,go,picked,ite_true,bind,Except.bind,Bool.true_eq] using arm fuel
  | false =>
    obtain ⟨n,lo,hi,arm⟩ := choice.onFalse.exec_steps (program := program) (policy := policy) (stack := stack) (m := m) s
    refine ⟨1+n,by omega,by omega,?_⟩
    intro fuel
    rw [Nat.add_assoc,Nat.add_comm 1 (n+fuel)]
    simpa [exec,go,picked,choice.sameSlot,choice.sameFinish,bind,Except.bind] using arm fuel

end Vive.Core.LiteralBranches
