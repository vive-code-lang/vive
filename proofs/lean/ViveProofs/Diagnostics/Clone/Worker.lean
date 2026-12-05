-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Rows
import ViveProofs.Diagnostics.Clone.Instruction
import Vive.Core.Instantiation.ReachProof

/-! From a successful generic clone, recover the precise declaration
    of its selected source instance, including the final label and
    instruction indices of reified blocks. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower

def Header (base result : Proc) :=
  result.origin = base.origin ∧ result.sourceName = base.sourceName ∧ result.location = base.location

theorem scope (q : Proc) :
    let d := ValueInputs.bodyScope q
    Header q d ∧ d.body = q.body := by
  unfold ValueInputs.bodyScope
  dsimp only [Id.run,bind,pure,Id.instMonad]
  split <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

def bindings (d : Proc) (inst : ProcInstance) := d.params.zip inst.types

def emitter (program : Checked) (named : List (ProcInstance × String))
    (keyName : Keys.Kind → Ty → String) (source : Proc) (inst : ProcInstance)
    (locals : List Slot) (line : Line) (ins : Instr) (following : List (Instr × Nat)) (clock := concurrent program named) :=
  let d := ValueInputs.bodyScope source
  reifyInstruction program named keyName d (bindings source inst) locals line ins following clock

def copied (d : Proc) := d.nativeLeaf.isSome || d.byteMap.isSome

private theorem copied_scope (q : Proc) : copied (ValueInputs.bodyScope q) = copied q := by
  unfold ValueInputs.bodyScope
  split <;> rfl

def initial (d : Proc) (inst : ProcInstance) :=
  d.locals.map fun s => {s with ty := s.ty.subst (bindings d inst)}

def Output (program : Checked) (named : List (ProcInstance × String))
    (keyName : Keys.Kind → Ty → String) (source : CheckedProc) (inst : ProcInstance) (symbol : String) (out : Proc) (clock := concurrent program named) :=
  let d := ValueInputs.bodyScope source.decl
  out.name = symbol ∧ Header source.decl out ∧
    if copied d then out.body = source.decl.body
    else ∃ live, source.reachable = .ok live ∧
      Blocks source.decl.body (bindings source.decl inst) (emitter program named keyName source.decl inst (clock := clock)) live (initial source.decl inst)
        0 out.locals out.labels out.body.toList

theorem selected (done : KeyLower.clone program named nameAt inst symbol keyName clock = .ok out) :
    ∃ q, program.findProc? inst.name = some q ∧ Output program named keyName q inst symbol out clock := by
  unfold KeyLower.clone at done
  obtain ⟨q,lookup,done⟩ := Result.bind_ok done
  have found : program.findProc? inst.name = some q := by
    unfold Checked.procedure at lookup
    cases h : program.findProc? inst.name <;> rw [h] at lookup <;> cases lookup; rfl
  refine ⟨q,found,?_⟩
  simp only [Output,copied_scope]
  unfold copied
  by_cases external_ : q.decl.nativeLeaf.isSome
  · simp only [external_,Bool.true_or,ite_true] at done ⊢
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    exact ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  simp only [Bool.eq_false_iff.mpr external_,Bool.false_eq_true,ite_false,Bool.false_or,pure_bind] at done ⊢
  cases map : q.decl.byteMap
  · simp only [map,Option.isSome_none,Bool.false_eq_true,ite_false,pure_bind] at done ⊢
    obtain ⟨live,reached,done⟩ := Result.bind_ok done
    obtain ⟨⟨ls,labels,rows⟩,visit_,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    obtain ⟨_,_,rfl,lines,chain⟩ := expand visit_
    refine ⟨rfl,⟨rfl,rfl,rfl⟩,live,reached,?_⟩
    change Blocks _ _ _ _ _ _ _ _ rows.toList
    rw [lines]
    exact chain
  · simp only [map,Option.isSome_some,ite_true] at done ⊢
    cases Except.ok.inj done
    exact ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩

end ViveProofs.Diagnostics.Clone
