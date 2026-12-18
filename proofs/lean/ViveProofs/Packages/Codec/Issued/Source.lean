-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Offered
import ViveProofs.CoreSyntax.Linked.Direct

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open CoreSyntax
open Vive.Frontend (Vocabulary Inputs)
open Vive.Compiler.Package (admissionProgram bindData bindDisposers preparedSource)

def Bare (d : Proc) := d.nativeLeaf = none ∨ (d.body = #[] ∧ d.isMethod = false)
def Parsed (p : Program) := ∀ d ∈ p.procs, Bare d

private theorem table (run : WordTable.procedure name file loc hidden width rows sourceName = .ok p) : Bare p := by
  unfold WordTable.procedure at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  split at run <;> cases run
  exact .inl rfl

theorem procedure_shape (run : Linked.read v f raw = .ok p) : Bare p := by
  unfold Linked.read Vive.Frontend.procedure Vive.Frontend.Vocabulary.scoped at run
  cases route : raw.worker <;> simp only [route,bind_assoc,pure_bind] at run
  case map spec => cases run; right; simp [MapSpec.declaration,MapSpec.procedure,Id.run]
  case table w => exact table run
  all_goals
    obtain ⟨q,head,run⟩ := Result.bind_ok run
    obtain ⟨_,frame⟩ := Resolved.read_iff.mp (Linked.problem_iff.mp head)
    have empty : q.body = #[] := congrArg Proc.body frame.result
    have ordinary : q.isMethod = false := congrArg Proc.isMethod frame.result
    have plain : q.nativeLeaf = none := congrArg Proc.nativeLeaf frame.result
  case method => cases run; exact .inl plain
  case code =>
    have h := (Body.finished run).header
    exact .inl ((congrArg Proc.nativeLeaf h).trans plain)
  case foreign =>
    repeat' obtain ⟨_,_,run⟩ := Result.bind_ok run
    cases run; exact .inr ⟨empty,ordinary⟩

theorem linked (ok : Vive.Frontend.parseLinked modules = .ok source) : Parsed source.program := by
  obtain ⟨_,_,plan⟩ := Linked.parseLinked_iff.mp ok
  intro d hit
  obtain ⟨module_,_,file,_,decl,_,raw,_,read⟩ := plan.members.mp hit
  exact procedure_shape read

theorem authored (ok : Vive.Frontend.packageDeclarations modules headers = .ok (source,hs)) :
    Parsed (preparedSource source.program dep symbols origins) := by
  obtain ⟨_,_,more⟩ := Result.bind_ok ok
  obtain ⟨_,parsed,more⟩ := Result.bind_ok more
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done
  have proof : Parsed (bindData (bindDisposers source.program dep.records) symbols) := by
    intro d mem
    obtain ⟨src,hit,_,rfl⟩ := Publication.data_source mem
    rw [Publication.bound_procs] at hit
    exact linked parsed src hit
  unfold preparedSource admissionProgram
  split
  · exact proof
  · intro d hit
    obtain ⟨src,m,rfl⟩ := List.mem_map.mp hit
    exact proof src m

end ViveProofs.Packages.Codec.Issued
