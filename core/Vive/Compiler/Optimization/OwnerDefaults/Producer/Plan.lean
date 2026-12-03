-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Review
import Vive.Core.Typing.Contracts

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

open Core
variable {g : Checked} {q : CheckedProc} {pc : Nat} {rs : ZeroRanges}

private def place (program : Procedures) (q : CheckedProc) (out : Initialization.Plan) (i : Nat) :=
  q.code[i]?.elim out (Initialization.install program q out i)

private theorem scanned (program : Procedures) (q : CheckedProc) :
    Initialization.select program q = (List.range q.code.size).foldl (place program q) {} := by
  let f := place program q
  simp [-List.forIn'_yield_eq_foldl,Initialization.select,Std.Range.forIn'_eq_forIn'_range',Id.run]
  apply Eq.trans (b := forIn' (m := Id) (List.range q.code.size) {} (fun i _ acc => ForInStep.yield (f acc i)))
  · apply List.forIn'_congr List.range_eq_range'.symm rfl
    intro i hi acc
    simp only [f,place,getElem?_pos q.code i (List.mem_range.mp hi),Option.elim_some]
  · rw [List.forIn'_yield_eq_foldl,List.foldl_attach (f := f)]

private theorem collected (program : Procedures) (q : CheckedProc) (ids : List Nat) (out : Initialization.Plan)
    (picked : (ids.foldl (place program q) out)[pc]? = some rs) :
    out[pc]? = some rs ∨ ∃ instr, q.code[pc]? = some instr ∧ proposed program q instr = some rs := by
  induction ids generalizing out with
  | nil => exact .inl picked
  | cons i rest ih =>
    rcases ih _ picked with old|issued
    · unfold place at old
      cases item : q.code[i]? <;> rw [item] at old
      · exact .inl old
      · rename_i ins
        simp only [Option.elim_some,Initialization.install] at old
        cases sel : proposed program q ins <;> rw [sel] at old
        · exact .inl old
        · rw [Std.HashMap.getElem?_insert] at old
          split at old
          · rename_i eq
            rw [beq_iff_eq] at eq
            subst pc
            exact .inr ⟨ins,item,sel.trans old⟩
          · exact .inl old
    · exact .inr issued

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
  rw [scanned] at selected
  rcases collected _ q _ {} selected with empty|⟨_,site,found⟩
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
