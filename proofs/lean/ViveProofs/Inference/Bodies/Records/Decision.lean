-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Supply

/-! The ordinary check of a group of record procedures
    is decided from the nominal inputs supplied by
    private discovery and the lexical body judgment. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Setup (Answer Known Installation Environments Computes installation answers fresh)

def rule (s : Headers.Schema) (work : Array Work) : Rule World Unit := fun w _ => Joint s.env none w work.toList
def Admissible (s : Headers.Schema) (work : Array Work) (answer : Answer) :=
  PrincipalType (Environments s answer) (rule s work) s.env ()

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {answer : Answer}

theorem criterion (prep : prepare work env ext ts = .ok checker) (h : Installation checker.problem z)
    (ans : Known z = answer) : Solvable z work = Admissible (Headers.specification work env ts) work answer := by
  unfold Solvable Admissible language rule
  rw [Setup.environment prep h,(Setup.fresh prep h).noBinder,Setup.alternatives prep h ans]
  rfl

theorem computes_iff (supply : Headers.Supplies work env ts answer)
    (src : Source (Headers.specification work env ts) work answer) :
    (∃ rows out, Computes work env ext ts rows out) ↔
      Headers.LegalHeaders work env ext ∧ Admissible (Headers.specification work env ts) work answer := by
  have test {checker z} (prep : prepare work env ext ts = .ok checker)
      (run : privateInputs (Headers.declarations work) checker.problem = .ok () z) :
      (∃ rows out, Group.solve work z = .ok rows out) ↔ Admissible (Headers.specification work env ts) work answer := by
    have ins := installation (Headers.prepared prep).catalog run
    have ans := Setup.answers supply prep run
    rw [solve_iff (profile prep ins ans src) (fresh prep ins),criterion prep ins ans]
  rw [←Headers.setup_iff work env ext ts]
  constructor
  · rintro ⟨_,_,_,_,prep,install,run⟩
    exact ⟨⟨_,_,prep,install⟩,(test prep install).mp ⟨_,_,run⟩⟩
  · rintro ⟨⟨_,_,prep,install⟩,type_⟩
    obtain ⟨rows,out,ok⟩ := (test prep install).mpr type_
    exact ⟨rows,out,_,_,prep,install,ok⟩


abbrev gathered (work : Array Work) (env : TypeEnv) (ts : Headers.Templates) :=
  Headers.Guarded.Principal (Headers.specification work env ts) (Headers.declarations work)

theorem computes_guarded (proof : Headers.Guarded.Covered (Headers.specification work env ts) (Headers.declarations work))
    (src : Source (Headers.specification work env ts) work (gathered work env ts)) :
    (∃ rows out, Computes work env ext ts rows out) ↔
      Headers.LegalHeaders work env ext ∧ Admissible (Headers.specification work env ts) work (gathered work env ts) :=
  computes_iff proof.supplies src

end ViveProofs.Inference.Bodies.Records
