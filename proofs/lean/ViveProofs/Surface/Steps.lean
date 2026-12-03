-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment

/-! A jump changes only the program counter. At every other aligned
    instruction, the source and target agree on the action to perform. -/

namespace ViveProofs
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine
open Vive.Compiler.Correspondence

theorem jumpStep {f : Frame} (hit : f.proc.code[f.pc]? = some (.jump dst)) :
    Provider.Step p policy oracle f ks m start (.next { f with pc := dst } ks m) start :=
  .ordinary (by simp [advance,hit,pure,Except.pure])

theorem stepJump {f : Frame} (hit : f.proc.code[f.pc]? = some (.jump dst))
    (step : Provider.Step p policy oracle f ks m start next host) :
    next = .next { f with pc := dst } ks m ∧ host = start := by
  cases step with
  | ordinary ran =>
    simp only [advance,hit,pure,Except.pure,Except.ok.injEq] at ran
    exact ⟨ran.symm,rfl⟩
  | foreign call =>
    cases call with
    | dispatch site _ _ _ _ => simp [hit] at site

namespace Surface

inductive Action where
  | op (instr : Op)
  | ret (ok : Bool)
  | fault

def action : Option Instr → Option Action
  | some (.step op _ _) => some (.op op)
  | some (.ret ok) => some (.ret ok)
  | some .fault => some .fault
  | _ => none

theorem actions (site : Alignment.Site p q names a b i j)
    (nonjump : ∀ dst, a.code[i]? ≠ some (.jump dst)) :
    ∃ op, action a.code[i]? = some op ∧ action b.code[Alignment.head b j]? = some op := by
  cases hit : a.code[i]? with
  | none =>
    obtain ⟨_,valid⟩ := site.body.visit site.local_ i j site.reached
    simp [Alignment.edges,hit,throw] at valid
  | some ins =>
    cases ins with
    | jump dst => exact (nonjump dst hit).elim
    | ret ok => exact ⟨.ret ok,rfl,by rw [site.exit hit (.inr ⟨ok,rfl⟩)]; rfl⟩
    | fault => exact ⟨.fault,rfl,by rw [site.exit hit (.inl rfl)]; rfl⟩
    | step op y z =>
      obtain ⟨_,_,target,_⟩ := site.step hit
      exact ⟨.op op,rfl,by rw [target]; rfl⟩

theorem action_eq (site : Alignment.Site p q names a b i j)
    (nonjump : ∀ dst, a.code[i]? ≠ some (.jump dst)) :
    action a.code[i]? = action b.code[Alignment.head b j]? := by
  obtain ⟨_,left,right⟩ := actions site nonjump
  exact left.trans right.symm

end Surface
end ViveProofs
