-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Exports
import ViveProofs.Inference.Templates.Origins

/-! The purity checks operate on the exact closed worker names and
    public scheme references of the returned module. After successful
    ordinary elaboration, those two transitive obligations are necessary
    and sufficient for the final module to be published. -/

namespace ViveProofs.Inference.Templates.Purity

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (collect checkPure checkPublicPure exported)
open ViveProofs.Parser (Reads finish_iff)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

theorem worker_names {out : CheckedModule} (plans : collect src env pub = .ok ts)
    (start : prepare ws env ext ts = .ok checker)
    (solved : Reads (solveGroup src ws ts pub) checker.problem (out.functions,ids) z) :
    (· ∈ ids) = (· ∈ out.instances) := by
  have h := (Headers.prepared start).env
  obtain ⟨s,q,log,report,rfl⟩ := solve_report_roots (h.symm ▸ plans) solved (usable_checker start)
  apply predicate
  intro key
  rw [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,Std.HashMap.mem_keys]
  simp only [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,report.instances]

def ValidModule (ts : Table) (pub : Visible) (out : CheckedModule) :=
  Pure out.types out.functions (· ∈ out.instances) ∧
  Pure out.types out.functions (Helpers out.types ts pub)

def Generated (src : Array Input) (env : TypeEnv) (ext pub : Visible) (fs : Array CheckedFunction) :=
  ∃ checker ids z, prepare (workList src) env ext (schemes env src) = .ok checker ∧
    Reads (solveGroup src (workList src) (schemes env src) pub) checker.problem (fs,ids) z

def Assembled (env : TypeEnv) (out : CheckedModule) :=
  out = {assemble env out.functions with numericSchemes := out.numericSchemes}

/-- The premise about generated rows identifies ordinary body
    inference and the closed instance queue. The remaining criteria
    refer only to declarations and to the returned checked graph. -/
theorem checkPrepared_iff (src : Array Input) (env : TypeEnv) (ext pub : Visible) (out : CheckedModule) :
    checkPrepared src env ext pub = .ok out ↔
      Lexical.WellFormed src env pub ∧ Generated src env ext pub out.functions ∧ Assembled env out ∧
        ValidModule (schemes env src) pub out ∧ Exports out.types (schemes env src) pub out.numericSchemes := by
  unfold checkPrepared
  constructor
  · intro ok
    obtain ⟨ts,plans,ok⟩ := bind_ok.mp ok
    obtain ⟨legal,rfl⟩ := (Lexical.collect_iff ..).mp plans
    obtain ⟨checker,start,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨⟨fs,ids⟩,z⟩,done_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,checked_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,public_,ok⟩ := bind_ok.mp ok
    obtain ⟨rows,export_,ok⟩ := bind_ok.mp ok
    cases Except.ok.inj ok
    let result := assemble env fs
    have solved := finish_iff.mp done_
    have valid := (checked_iff ..).mp checked_
    rw [worker_names (out := result) plans start solved] at valid
    refine ⟨legal,⟨checker,ids,z,start,solved⟩,rfl,⟨valid,?_⟩,?_⟩
    · exact (collected_iff plans ..).mp public_
    · exact (exported_iff ..).mp export_
  · rintro ⟨legal,⟨checker,ids,z,start,solved⟩,shape,⟨valid,public_⟩,rows⟩
    have plans := (Lexical.collect_iff ..).mpr ⟨legal,rfl⟩
    have envEq := congrArg CheckedModule.types shape
    change out.types = (assemble env out.functions).types at envEq
    rw [envEq] at valid public_ rows
    rw [← worker_names plans start solved] at valid
    apply bind_ok.mpr; refine ⟨_,plans,?_⟩
    apply bind_ok.mpr; refine ⟨checker,start,?_⟩
    apply bind_ok.mpr; refine ⟨((out.functions,ids),z),finish_iff.mpr solved,?_⟩
    apply bind_ok.mpr; refine ⟨(),(checked_iff ..).mpr valid,?_⟩
    apply bind_ok.mpr; refine ⟨(),(collected_iff plans ..).mpr public_,?_⟩
    apply bind_ok.mpr; exact ⟨out.numericSchemes,(exported_iff ..).mpr rows,pure_ok.mpr shape.symm⟩

theorem checkPrepared_valid (ok : checkPrepared src env ext pub = .ok out) :
    ValidModule (schemes env src) pub out := ((checkPrepared_iff ..).mp ok).2.2.2.1

theorem checkProgram_valid (ok : checkProgram src imports = .ok out) :
    ∃ env, environment src imports = .ok env ∧ ValidModule (schemes env src) {} out := by
  obtain ⟨env,read,h⟩ := bind_ok.mp ok
  exact ⟨env,read,checkPrepared_valid h⟩

theorem accepts (src : Array Input) (env : TypeEnv) (ext pub : Visible) (fs : Array CheckedFunction) :
    (∃ out, checkPrepared src env ext pub = .ok out ∧ out.functions = fs) ↔
      Lexical.WellFormed src env pub ∧ Generated src env ext pub fs ∧
        ValidModule (schemes env src) pub (assemble env fs) := by
  constructor
  · rintro ⟨out,ok,rfl⟩
    obtain ⟨legal,generated,shape,valid,_⟩ := (checkPrepared_iff ..).mp ok
    rw [shape] at valid
    exact ⟨legal,generated,valid⟩
  · rintro ⟨legal,generated,valid⟩
    have plans := (Lexical.collect_iff ..).mpr ⟨legal,rfl⟩
    obtain ⟨rows,ok⟩ := has_exports plans (assemble env fs).types
    refine ⟨{assemble env fs with numericSchemes := rows},?_,rfl⟩
    exact (checkPrepared_iff ..).mpr ⟨legal,generated,rfl,valid,(exported_iff ..).mp ok⟩

end ViveProofs.Inference.Templates.Purity
