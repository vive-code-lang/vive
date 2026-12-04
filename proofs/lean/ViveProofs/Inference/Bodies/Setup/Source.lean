-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Profile
import ViveProofs.Inference.Bodies.Group.Solve
import ViveProofs.Inference.Headers.Decide

/-! A producer issuing a source-position answer for each initial
    known slot determines exactly the models at group entry.
    The remaining computation is specified using source alone. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

def rule (s : Headers.Schema) (work : Array Work) : Rule World Unit :=
  fun w _ => Group.Joint s.env none w work.toList

def Admissible (s : Headers.Schema) (work : Array Work) (answer : Answer) :=
  PrincipalType (Environments s answer) (rule s work) s.env ()

def Computes (work : Array Work) (env : TypeEnv) (ext : Std.HashSet String)
    (ts : Headers.Templates) (rows : Array Inferred) (out : Problem) :=
  ∃ checker z, prepare work env ext ts = .ok checker ∧ privateInputs (Headers.declarations work) checker.problem = .ok () z ∧
    Group.solve work z = .ok rows out

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {answer : Answer}

theorem language (prep : prepare work env ext ts = .ok checker) (h : Installation checker.problem z) :
    Group.language z work.toList = rule (Headers.specification work env ts) work := by
  unfold Group.language rule
  rw [environment prep h,(fresh prep h).noBinder]
  rfl

theorem criterion (prep : prepare work env ext ts = .ok checker) (h : Installation checker.problem z)
    (ans : Known z = answer) : Group.Solvable z work = Admissible (Headers.specification work env ts) work answer := by
  unfold Group.Solvable Admissible
  rw [environment prep h,language prep h,alternatives prep h ans]
  rfl

theorem computes_iff (supply : Headers.Supplies work env ts answer)
    (src : Profile (Headers.specification work env ts) work answer) :
    (∃ rows out, Computes work env ext ts rows out) ↔
      Headers.LegalHeaders work env ext ∧ Admissible (Headers.specification work env ts) work answer := by
  have test {checker z} (prep : prepare work env ext ts = .ok checker)
      (run : privateInputs (Headers.declarations work) checker.problem = .ok () z) :
      (∃ rows out, Group.solve work z = .ok rows out) ↔ Admissible (Headers.specification work env ts) work answer := by
    have ins := installation (Headers.prepared prep).catalog run
    have ans := answers supply prep run
    rw [Group.solve_iff (profile prep ins ans src) (fresh prep ins),criterion prep ins ans]
  rw [←Headers.setup_iff work env ext ts]
  constructor
  · rintro ⟨_,_,_,_,prep,install,run⟩
    exact ⟨⟨_,_,prep,install⟩,(test prep install).mp ⟨_,_,run⟩⟩
  · rintro ⟨⟨_,_,prep,install⟩,type_⟩
    obtain ⟨rows,out,ok⟩ := (test prep install).mpr type_
    exact ⟨rows,out,_,_,prep,install,ok⟩

theorem actual (ok : checkPrepared units env ext pub = .ok out) :
    ∃ ts rows z, Templates.collect units env pub = .ok ts ∧ Computes (workList units) env ext ts rows z := by
  unfold checkPrepared at ok
  obtain ⟨ts,templates,ok⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨checker,prep,ok⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨⟨_,z⟩,result,_⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨first,rows,v,load,done_⟩ := Group.group_prefix (ViveProofs.Parser.finish_iff.mp result)
  exact ⟨ts,rows,v,templates,checker,first,prep,load,done_⟩

end ViveProofs.Inference.Bodies.Setup
