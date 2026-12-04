-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Source
import ViveProofs.Inference.Bodies.Setup.Position
import ViveProofs.Inference.Headers.Guarded.Principal

/-! A position in the closed group is known precisely when every
    joint typing of its declarations gives it the same type. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations)

def Required (s : Headers.Schema) (work : Array Work) (answer : Answer) (addr : Headers.Address) (ty : Ty) :=
  ∀ w ds, Environments s answer w → Group.Joint s.env none w work.toList ds → position addr w = some ty

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {answer : Answer}

theorem produced (prep : prepare work env ext ts = .ok checker) (ins : Installation checker.problem z)
    (ans : Known z = answer) (ctx : Captures z.store.size (world z)) (built : Group.Builds z work)
    (read : Group.solve work z = .ok rows out) : Known out = Required (specification work env ts) work answer := by
  funext a t
  apply propext
  rw [built_positions ctx built (fresh prep ins) read,language prep ins]
  unfold Determines Solution
  rw [alternatives prep ins ans]
  exact ⟨fun all w ds h j => all w () ds ⟨h,j⟩,fun all w _ ds h => all w ds h.1 h.2⟩

theorem principal (supply : Headers.Supplies work env ts answer)
    (src : Profile (specification work env ts) work answer) (run : Computes work env ext ts rows out) :
    Known out = Required (specification work env ts) work answer := by
  obtain ⟨checker,z,prep,load,read⟩ := run
  have ins := installation (Headers.prepared prep).catalog load
  have ans := answers supply prep load
  have p := profile prep ins ans src
  exact produced prep ins ans p.start.inputs.captures (Group.generates p) read

def initialAnswer (s : Headers.Schema) (work : Array Work) := Headers.Guarded.Principal s (declarations work)

theorem inferred_iff (shape : Headers.Guarded.Covered (specification work env ts) (declarations work))
    (src : Profile (specification work env ts) work (initialAnswer (specification work env ts) work)) :
    (∃ rows out, Computes work env ext ts rows out) ↔ Headers.LegalHeaders work env ext ∧
      Admissible (specification work env ts) work (initialAnswer (specification work env ts) work) :=
  computes_iff shape.supplies src

theorem inferred_position (shape : Headers.Guarded.Covered (specification work env ts) (declarations work))
    (src : Profile (specification work env ts) work (initialAnswer (specification work env ts) work))
    (run : Computes work env ext ts rows out) :
    Known out = Required (specification work env ts) work (initialAnswer (specification work env ts) work) :=
  principal shape.supplies src run

theorem accepted (ok : checkPrepared units env ext pub = .ok out) (collect : Templates.collect units env pub = .ok ts)
    (supply : Headers.Supplies (workList units) env ts answer)
    (src : Profile (specification (workList units) env ts) (workList units) answer) :
    let work := workList units
    let s := specification work env ts
    Admissible s work answer ∧ ∃ rows z, Computes work env ext ts rows z ∧ Known z = Required s work answer := by
  obtain ⟨_,rows,z,got,run⟩ := actual ok
  cases Except.ok.inj (got.symm.trans collect)
  exact ⟨((computes_iff supply src).mp ⟨rows,z,run⟩).2,rows,z,run,principal supply src run⟩

end ViveProofs.Inference.Bodies.Setup
