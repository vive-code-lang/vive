-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Allocation
import ViveProofs.Diagnostics.Clone.Points
import ViveProofs.Diagnostics.SourceRows.Allocated

/-! Identify the exact reachable original fault block behind each reified fault. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open KeyLower

private theorem payload (source : Line) (eq : source.words = ["fault"]) :
    Signatures.lexical source = Signatures.lexical (Clone.written leaves bs source (.text ["fault"])) := by
  have content := SourceRows.exact_fault eq
  unfold Clone.written
  rw [←content]
  rfl

/-- On a body from ordinary admission, each reified fault is the
    one-instruction block of an actual reachable fault before cloning. -/
theorem reachable {o : Admission.Origin} {i : Nat} (check_ : o.Produces p concrete g)
    (mem : q ∈ g.procs) (made : Clone.Output g named keyName q inst sym out)
    (reifies : Clone.copied (ValueInputs.bodyScope q.decl) = false)
    (hit : out.body[i]? = some line) (words : line.words = ["fault"]) :
    ∃ (pc : Nat) (source : Line), ProcFlow.Visited q.code pc ∧ q.code[pc]? = some .fault ∧
      q.decl.body[pc]? = some source ∧ source.words = ["fault"] ∧
      (blockName pc,i) ∈ out.labels ∧ line = Clone.written (privateLeaves g.procedure named) (Clone.bindings q.decl inst) source (.text ["fault"]) := by
  obtain ⟨_,op,pc,_,visit,ins,origin,_⟩ := made.locate reifies hit
  obtain ⟨_,_,_,src,_,read,_⟩ := Sites.issued check_ mem ins
  have eq : q.decl.body[pc]! = src := by
    obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp read
    exact getElem!_pos q.decl.body pc inside
  obtain ⟨_,tail,base,locals,code,extra,_,label,le,ran,found⟩ := origin
  rw [eq] at ran found
  have typed := allocated check_ mem ins read
  obtain ⟨rfl,output⟩ := reified typed ran (List.mem_of_getElem? found) words
  obtain ⟨_,_,_,raw_,_,spelling,at_⟩ := SourceRows.fault check_ mem ins
  have word : src.words = ["fault"] := Option.some.inj (at_.symm.trans read) ▸ spelling
  refine ⟨pc,src,visit,ins,read,word,?_,output⟩
  simp only [Clone.emitter,Clone.fault] at ran
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
  have small := (List.getElem?_eq_some_iff.mp found).1
  change i - base < 1 at small
  rwa [show i = base by omega]

theorem copy {o : Admission.Origin} (check_ : o.Produces p concrete g)
    (mem : q ∈ g.procs) (made : Clone.Output g named keyName q inst sym out) :
    Signatures.Retains q.decl out := by
  refine ⟨made.2.1,?_⟩
  by_cases old : Clone.copied (ValueInputs.bodyScope q.decl)
  · have same := made.2.2
    simp only [old,if_true] at same
    rw [same]
    exact (Signatures.Retains.refl _).positions
  intro row m
  obtain ⟨index,h⟩ := Array.mem_iff_getElem?.mp m
  refine ⟨?_,fun fault => ?_⟩
  · obtain ⟨_,op,pc,_,_,ins,_,loc⟩ := made.locate (Bool.eq_false_iff.mpr old) h
    obtain ⟨_,_,_,parent,_,at_,_⟩ := Sites.issued check_ mem ins
    obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    rw [loc,getElem!_pos q.decl.body pc inside]
    exact .row (Array.getElem_mem _)
  obtain ⟨pc,source,_,_,seen,words,_,rfl⟩ := reachable check_ mem made (Bool.eq_false_iff.mpr old) h fault
  exact ⟨pc,source,seen,payload _ words⟩

end ViveProofs.Diagnostics.Specialization
