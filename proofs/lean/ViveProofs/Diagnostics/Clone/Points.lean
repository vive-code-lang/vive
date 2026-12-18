-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Clone.Worker

/-! The source index of a clone's row, and the range of rows arising
    from an original reachable instruction. A fault reifies to a
    single fault at the original source line. -/
namespace ViveProofs.Diagnostics.Clone
open Vive.Core KeyLower

variable {p : Checked} {named : List (ProcInstance × String)} {keyName : Keys.Kind → Ty → String}
    {q : CheckedProc} {inst : ProcInstance} {symbol : String} {out : Proc}

theorem Output.locate {i : Nat} (spec : Output p named keyName q inst symbol out)
    (reifies : copied (ValueInputs.bodyScope q.decl) = false) (found : out.body[i]? = some line) :
    ∃ live op pc, q.reachable = .ok live ∧ ProcFlow.Visited q.code pc ∧ q.code[pc]? = some op ∧
      Origin (privateLeaves p.procedure named) q.decl.body (bindings q.decl inst) (emitter p named keyName q.decl inst) live out.labels i line op pc ∧
      line.location = q.decl.body[pc]!.location := by
  simp only [Output,reifies,Bool.false_eq_true,ite_false] at spec
  obtain ⟨live,run,rows⟩ := spec.2.2
  obtain ⟨op,pc,origin⟩ := rows.locate (by simpa using found)
  obtain ⟨at_,loc⟩ := origin.position
  obtain ⟨_,reachable,ins⟩ := (CheckedProc.reachable_iff run).mp at_
  exact ⟨live,op,pc,run,reachable,ins,by simpa using origin,loc⟩

/-- A reified row with a source location came from an actual body
    entry at the reachable instruction identified by its block. -/
theorem Output.site {i : Nat} (spec : Output p named keyName q inst symbol out)
    (reifies : copied (ValueInputs.bodyScope q.decl) = false) (found : out.body[i]? = some line)
    (known : line.location ≠ "") :
    ∃ live op pc old, q.reachable = .ok live ∧ ProcFlow.Visited q.code pc ∧ q.code[pc]? = some op ∧
      q.decl.body[pc]? = some old ∧ line.location = old.location ∧
      Origin (privateLeaves p.procedure named) q.decl.body (bindings q.decl inst) (emitter p named keyName q.decl inst) live out.labels i line op pc := by
  obtain ⟨live,op,pc,run,visited,ins,source,loc⟩ := spec.locate reifies found
  by_cases inside : pc < q.decl.body.size
  · exact ⟨live,op,pc,_,run,visited,ins,getElem?_pos q.decl.body pc inside,by rwa [getElem!_pos q.decl.body pc inside] at loc,source⟩
  rw [loc,getElem!_neg q.decl.body pc inside] at known
  exact (known rfl).elim

/-- A reachable source operation occupies one to three consecutive
    rows at its generated block label. The instruction reifier and
    optional key snapshot determine their contents. -/
theorem Output.slice (spec : Output p named keyName q inst symbol out)
    (reifies : copied (ValueInputs.bodyScope q.decl) = false)
    (run : q.reachable = .ok live) (member : (op,pc) ∈ live) (row : q.decl.body[pc]? = some line) :
    ∃ before after pre rest acc items extra, live = pre ++ (op,pc)::rest ∧
      emitter p named keyName q.decl inst acc line op rest = .ok (items,extra) ∧
      let part := segment (privateLeaves p.procedure named) (bindings q.decl inst) line items extra
      0 < part.length ∧ part.length ≤ 3 ∧ (blockName pc,before.length) ∈ out.labels ∧
        out.body.toList = before ++ part ++ after := by
  simp only [Output,reifies,Bool.false_eq_true,ite_false] at spec
  obtain ⟨other,ran,rows⟩ := spec.2.2
  cases Except.ok.inj (ran.symm.trans run)
  obtain ⟨before,after,pre,rest,acc,items,extra,seq,emit,text,label⟩ := rows.slice member
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  rw [getElem!_pos q.decl.body pc inside] at emit text
  obtain ⟨pos,limit⟩ := width emit
  exact ⟨before,after,pre,rest,acc,items,extra,seq,emit,pos,limit,by simpa using label,text⟩

/-- The named block for each original fault starts at a single row
    containing the reified fault with that row’s original metadata. -/
theorem Output.fault (spec : Output p named keyName q inst symbol out)
    (reifies : copied (ValueInputs.bodyScope q.decl) = false) (run : q.reachable = .ok live)
    (member : (.fault,pc) ∈ live) (row : q.decl.body[pc]? = some line) :
    ∃ index, (blockName pc,index) ∈ out.labels ∧
      out.body[index]? = some (written (privateLeaves p.procedure named) (bindings q.decl inst) line (.text ["fault"])) := by
  obtain ⟨before,after,_,_,_,_,_,_,emit,_,_,label,contents⟩ := spec.slice reifies run member row
  simp only [emitter,Clone.fault] at emit
  cases Except.ok.inj emit
  refine ⟨before.length,label,?_⟩
  have row : out.body.toList[before.length]? = some (written (privateLeaves p.procedure named) (bindings q.decl inst) line (.text ["fault"])) := by
    rw [contents]
    simp [segment]
  simpa using row

end ViveProofs.Diagnostics.Clone
