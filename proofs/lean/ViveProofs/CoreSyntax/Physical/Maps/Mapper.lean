-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared
import ViveProofs.CoreSyntax.Physical.Maps.Signature

/-! Core checking requires a separate destination for reversal
    and a mapper retaining the element and any captured input
    at both exits. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (MapSpec MapCapture Ty Proc Program)
open Vive.Core.Check (checkDeclarations checkLocal declaration_local)
open Header (bind_iff)

def required (s : MapSpec) := Ty.word :: s.capture.toList.map MapCapture.ty

def Contract (s : MapSpec) (d : Proc) :=
  d.params = [] ∧ d.args.map (·.ty) = required s ∧
    ∀ x ∈ d.args, x.live ∧ x.name ∈ d.yes ∧ x.name ∈ d.no

def Mapper (s : MapSpec) (p : Program) :=
  (s.reverseInput → s.separateOutput.isSome) ∧
    ∃ d, p.procs.find? (·.name == s.mapper) = some d ∧ Contract s d

private theorem compatible (s : MapSpec) :
    (s.reverseInput && s.inPlace) = false ↔ (s.reverseInput → s.separateOutput.isSome) := by
  cases h : s.reverseInput <;> cases e : s.separateOutput <;> simp [MapSpec.inPlace,e]

theorem mapper_iff : MapSpec.checkMapper s p = .ok () ↔ Mapper s p := by
  by_cases rev : (s.reverseInput && s.inPlace) = false
  · have pass := (compatible s).mp rev
    cases hit : p.procs.find? (fun d => d.name == s.mapper) with
    | none => simp [Mapper,MapSpec.checkMapper,hit,rev,bind,Except.bind,pure,Except.pure]
    | some d =>
      have shape : Mapper s p ↔ Contract s d := by
        exact ⟨fun ⟨_,_,eq,c⟩ => Option.some.inj (eq.symm.trans hit) ▸ c,fun c => ⟨pass,d,hit,c⟩⟩
      rw [shape]
      by_cases len : d.args.length = (required s).length
      · unfold required at len
        simp [MapSpec.checkMapper,hit,rev,len,bind,Except.bind,pure,Except.pure,Contract,required]
      · have impossible : ¬ Contract s d := fun ok => len (by simpa using congrArg List.length ok.2.1)
        unfold required at len
        simp only [MapSpec.checkMapper,hit,rev,Bool.false_eq_true,beq_iff_eq,len,if_false,pure_bind]
        exact iff_of_false (by intro h; cases h) impossible
  · have no : ¬ Mapper s p := fun m => rev ((compatible s).mpr m.1)
    have fail : (s.reverseInput && s.inPlace) = true := by cases h : (s.reverseInput && s.inPlace) <;> simp_all
    simp [MapSpec.checkMapper,fail,no,bind,Except.bind]

theorem checked (h : checkDeclarations program locals mode = .ok records)
    (mem : proc ∈ locals.getD program.procs) (owns : proc.byteMap = some s) : Mapper s program := by
  have read := declaration_local h mem
  unfold checkLocal at read
  obtain ⟨_,_,more⟩ := bind_iff.mp read
  rw [owns] at more
  obtain ⟨_,checked,_⟩ := bind_iff.mp more
  apply mapper_iff.mp
  cases e : s.checkMapper program with
  | ok _ => rfl
  | error _ => simp [e,Vive.Core.Check.atSource,Except.mapError] at checked

end ViveProofs.CoreSyntax.Physical.Maps
