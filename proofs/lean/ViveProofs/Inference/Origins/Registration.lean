-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Instances
import ViveProofs.Inference.Origins.Published
import ViveProofs.Inference.Templates.Gather

/-! The table of origins in a published function comes from a particular body read and its registered source header. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Effects.Generation (Sequence work_iff)
open Inference.Templates (schemes collect_headers)
open Vive.Core.Result (bind_ok)

def Worker (units : Array (String × ParsedModule)) (f : CheckedFunction) :=
  ∃ g : Generated f, ∃ env, Registration (workList units) (schemes env units) g.row.work g.formals

private theorem collect (prep : prepare (workList units) env ext (schemes env units) = .ok checker)
    (group : Reads (solveGroup units (workList units) (schemes env units) pub) checker.problem (fs,targets) z)
    (member : f ∈ fs) :
    ∃ g : Generated f, Registration (workList units) (schemes env units) g.row.work g.formals := by
  unfold solveGroup at group
  obtain ⟨_,_,seed,group⟩ := (reads_bind ..).mp group
  obtain ⟨_,_,read,group⟩ := (reads_bind ..).mp group
  obtain ⟨_,_,_,group⟩ := (reads_bind ..).mp group
  obtain ⟨_,_,solve,group⟩ := (reads_bind ..).mp group
  obtain ⟨_,_,_,group⟩ := (reads_bind ..).mp group
  obtain ⟨_,_,emit,group⟩ := (reads_bind ..).mp group
  cases group
  have initial := ordinary prep seed read (fun w m => ((work_iff units w).mp m).function)
  have records := expanded ((ViveProofs.Parser.loop_iff _).mp solve) initial
  obtain ⟨row,belongs,_,_,made⟩ := (Sequence.array emit).member (Array.mem_toList.mpr member)
  obtain ⟨shape,q,z,generated,header⟩ := records row (Array.mem_toList.mp belongs)
  obtain ⟨decl,path,origins⟩ := emitted made
  exact ⟨⟨row,q,z,generated,decl,path,decl ▸ shape,origins⟩,header⟩

theorem prepared_registration (ok : checkPrepared units env ext pub = .ok out) (member : f ∈ out.functions) :
    ∃ g : Generated f, Registration (workList units) (schemes env units) g.row.work g.formals := by
  unfold checkPrepared at ok
  obtain ⟨ts,ts_,ok⟩ := bind_ok ok
  cases (collect_headers ts_).2
  obtain ⟨checker,prep,ok⟩ := bind_ok ok
  obtain ⟨⟨⟨fs,names⟩,z⟩,solved,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact collect prep (ViveProofs.Parser.finish_iff.mp solved) member

theorem prepared_worker (ok : checkPrepared units env ext pub = .ok out) (member : f ∈ out.functions) : Worker units f :=
  let ⟨g,header⟩ := prepared_registration ok member
  ⟨g,env,header⟩

theorem Worker.retain (h : Worker units f) (decl : f'.decl = f.decl) (path : f'.path = f.path)
    (origin : f'.origins = f.origins) : Worker units f' := by
  obtain ⟨g,reg⟩ := h
  refine ⟨⟨g.row,g.initial,g.final_,g.generated,decl.trans g.decl,path.trans g.path,?_,origin.trans g.origins⟩,reg⟩
  rw [decl,g.shape]

theorem admitted_worker (ok : Effects.Admits units ext pub out) (member : f ∈ out.functions) : Worker units f := by
  obtain ⟨_,_,_,made,checked,_,views⟩ := ok
  obtain ⟨g,mem,eq⟩ := ((Effects.admitted_bodies checked).trans views.bodies).symm.member member
  have decl := congrArg CheckedFunction.decl eq.symm
  have path := congrArg CheckedFunction.path eq.symm
  have origin := congrArg CheckedFunction.origins eq.symm
  exact (prepared_worker made mem).retain decl path origin

theorem frontend_worker (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions) :
    Worker front.linked.units f :=
  admitted_worker (Effects.ordinary_frontend ok (Effects.ordinary_of_member ok member)) member

def Lexical (f : CheckedFunction) := ∃ fn, f.decl.value = .function fn ∧ accounted (Source (written fn) fn) f.origins

theorem Worker.lexical (w : Worker units f) (unique : Headers.UniqueNames (workList units)) : Lexical f := by
  obtain ⟨g,_,reg⟩ := w
  refine ⟨_,g.shape,?_⟩
  rw [←reg.own unique]
  exact g.edges

end ViveProofs.Inference.Origins
