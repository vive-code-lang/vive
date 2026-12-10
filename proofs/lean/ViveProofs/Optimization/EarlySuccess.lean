-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectSummary

namespace ViveProofs.Optimization
open Vive.Core

/-- The successful path through a checked worker writes only scratch slots.
    Its sole decision uses the original input values or literals. -/
inductive EmptyPath (code : Array Instr) (arity : Nat) (e : EarlySuccess) : Nat → Prop where
  | scratch (step : code[pc]? = some (.step (.set i a) yes no))
      (localSlot : arity ≤ i) (rest : EmptyPath code arity e yes) : EmptyPath code arity e pc
  | branch (step : code[pc]? = some (.step (.cmp e.op e.left e.right) yes no))
      (left : ∀ i, e.left = .reg i → i < arity)
      (right : ∀ i, e.right = .reg i → i < arity)
      (exit : code[if e.whenTrue then yes else no]? = some (.ret true)) :
      EmptyPath code arity e pc

private theorem selected {b : Bool} (hit : (if b then some v else none) = some e) :
    b = true ∧ v = e := by
  split at hit <;> simp_all

private theorem find_path (hit : EarlySuccess.find? code n pc = some e) :
    EmptyPath code n e pc := by
  rw [EarlySuccess.find?] at hit
  split at hit <;> try contradiction
  rename_i h
  split at hit <;> try contradiction
  · rename_i i a yes no step
    split at hit <;> try contradiction
    rename_i guard
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at guard
    exact .scratch (by rw [getElem?_pos code pc h, step]) guard.1 (guard.2.symm ▸ find_path hit)
  · rename_i op x y yes no step
    dsimp only at hit
    obtain ⟨valid, rfl⟩ := selected hit
    simp only [Bool.and_eq_true] at valid
    obtain ⟨⟨l,r⟩,ok⟩ := valid
    refine .branch (by rw [getElem?_pos code pc h, step]) ?_ ?_ ?_
    · intro i eq; change x = .reg i at eq; subst x; exact of_decide_eq_true l
    · intro i eq; change y = .reg i at eq; subst y; exact of_decide_eq_true r
    · dsimp only
      split at ok <;> simp_all
      split at ok <;> simp_all
termination_by code.size - pc

theorem early_success (hit : EarlySuccess.ofProc? p = some e) :
    EmptyPath p.code p.decl.args.length e 0 := by
  unfold EarlySuccess.ofProc? at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some] at hit
  obtain ⟨_,_,path⟩ := hit
  exact find_path path

end ViveProofs.Optimization
