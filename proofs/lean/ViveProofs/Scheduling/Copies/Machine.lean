-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Projection

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

namespace Projection
variable (b : Projection copies original) {f : Machine.Frame}

private theorem operands {v : Result α} {fn : α → β} (ok : fn <$> v = .ok r) : ∃ a, v = .ok a ∧ fn a = r := by
  cases v <;> cases ok; exact ⟨_,rfl,rfl⟩

theorem machine (loc : f.proc ∈ copies.procs) (run : Machine.advance copies policy f ks mem = .ok result_) :
    Machine.advance original policy (b.frame f) (b.stack ks) mem = .ok (b.next result_) := by
  unfold Machine.advance at run ⊢
  dsimp only [frame]
  rw [b.code _ loc]
  cases got : f.proc.code[f.pc]? with
  | none => simp [got,throw] at run
  | some ins =>
    simp only [got,Option.map] at *
    cases ins with
    | fault =>
      cases run
      simp only [redirect,stack,caller,frame,List.foldl_map,next,b.header]
      rfl
    | ret ok => cases ks <;> cases run <;> rfl
    | jump => cases run; rfl
    | step op yes no =>
      cases op
      case call name types args windows =>
        simp only [redirect] at run ⊢
        obtain ⟨input,pre,done⟩ := Result.bind_ok run
        simp only [pre,pure_bind]
        cases input with
        | none => cases done; rfl
        | some pair =>
          obtain ⟨_,_⟩ := pair
          obtain ⟨dest,found,done⟩ := Result.bind_ok done
          simp only [b.resolves found,b.header]
          split at done <;> try contradiction
          rename_i local_
          cases done
          simp [local_,b.resolves found,b.header,bind,Except.bind,pure,Except.pure,b.entry]
          rfl
      all_goals
        simp [redirect] at run ⊢
        obtain ⟨_,exec,eq⟩ := operands run
        cases eq
        rw [exec]; rfl

end Projection

end ViveProofs.Scheduling.Copies
