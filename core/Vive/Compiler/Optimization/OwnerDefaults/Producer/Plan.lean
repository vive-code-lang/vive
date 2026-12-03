-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Review
import Vive.Core.Typing.Contracts

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

open Core
variable {g : Checked} {q : CheckedProc} {pc : Nat} {rs : ZeroRanges}

private theorem collected (program : Procedures) (q : CheckedProc) (cursor : Nat) (out : Initialization.Plan)
    (picked : (collect program q cursor out)[pc]? = some rs) :
    out[pc]? = some rs ∨ ∃ instr, q.code[pc]? = some instr ∧ proposed program q instr = some rs := by
  fun_induction collect program q cursor out with
  | case1 i acc valid next ih =>
    rw [collect,dif_pos valid] at picked
    rcases ih picked with either|issued
    · unfold next at either
      cases choice : proposed program q q.code[i] <;> rw [choice] at either
      · exact .inl either
      · rw [Std.HashMap.getElem?_insert] at either
        split at either
        · rename_i same
          rw [beq_iff_eq] at same
          subst pc
          exact .inr ⟨_,getElem?_pos q.code i valid,choice.trans either⟩
        · exact .inl either
    · exact .inr issued
  | case2 i acc out_ => rw [collect,dif_neg out_] at picked; exact .inl picked

def index (g : Checked) := Thunk.mk fun _ => g.proceduresByName

private theorem resolver (entry : g.findProc? q.decl.name = some q) : resolve (index g) q = g.findProc? := by
  funext name
  unfold resolve
  split
  · rename_i hit
    rw [beq_iff_eq.mp hit,entry]
  · exact Typing.Contracts.indexed _ _

theorem created (entry : g.findProc? q.decl.name = some q)
    (selected : (Initialization.select (index g) q)[pc]? = some rs) :
    ∃ i w y z, q.code[pc]? = some (.step (.alloc i (.lit w)) y z) ∧ 0 < w.toNat ∧
      defaults g.findProc? (4*q.code.size+1) w.toNat ⟨q.decl.name,y,i,[]⟩ = some rs := by
  rcases collected _ q 0 {} selected with empty|⟨_,site,found⟩
  · simp at empty
  unfold proposed at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  rename_i nz
  rw [resolver entry] at found
  refine ⟨_,_,_,_,site,?_,found⟩
  rw [beq_iff_eq] at nz
  exact Nat.pos_of_ne_zero (fun eq => nz (UInt64.toNat_inj.mp eq))

theorem checked (entry : g.findProc? q.decl.name = some q)
    (selected : (Initialization.select (index g) q)[pc]? = some rs) :
    ∃ i w y z, q.code[pc]? = some (.step (.alloc i (.lit w)) y z) ∧
      ∃ regions, review g ⟨q.decl.name,y,i,[]⟩ w.toNat rs = .ok regions := by
  obtain ⟨_,_,_,_,h,pos,issued⟩ := created entry selected
  exact ⟨_,_,_,_,h,reviewed_plan pos issued⟩

end Vive.Compiler.Optimization.OwnerDefaults.Producer
