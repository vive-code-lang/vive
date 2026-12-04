-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Parameters

/-! Public results follow the source declaration’s initially vacant,
    success-live parameters in their original order. The issue and
    release counts describe the actual selected execution. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference
open KeyLower (ports Port port)

private theorem mapped (xs : List α) (f : α → β) (g : β → Result γ) :
    (xs.map f).mapM g = xs.mapM (g ∘ f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.mapM_cons,ih,Function.comp_apply]

private def publish (ps : List Port) (slots : Slots) : Result (List (String × UInt64)) :=
  (ps.zipIdx.filter (·.1.publishes)).mapM fun (s,i) => do return (s.name,← readInteger slots (.reg i))

private theorem rendered (d : Proc) (slots : Slots) : resultValues d slots = publish (ports d) slots := by
  simp only [resultValues,publish,ports,vacantParams,List.zipIdx_map,List.filter_map,List.filter_filter,
    mapped,Function.comp_def,port,Proc.liveOnExit,↓reduceIte,Bool.and_comm]
  rfl

theorem Parameters.outputs (h : Parameters p source g d) : resultValues source slots = resultValues d slots := by
  simp only [rendered,h.formals]

private theorem Parameters.status (h : Parameters p source g d) (out : Status source stop ok words fault_) :
    Status d stop ok words fault_ := by
  cases out with
  | success got => exact .success (h.outputs.symm.trans got)
  | refusal => exact .refusal
  | fault => exact .fault

theorem Parameters.report {report : RunReport} (h : Parameters p source g d) (out : Reported frame source stop final report regions) :
    Reported frame d stop final report regions :=
  ⟨h.status out.status,out.attempts,out.issued,out.released,out.held,out.external⟩

/-- The call as observed at the source signature. The worker and
    its literal pool are those selected for the actual execution. -/
def DeclaredRun (records : List Record) (decl : Proc) (e : Vive.Core.HostEntry) (xs : List HostInput) (fuel : Nat)
    (policy : RunPolicy) (report : RunReport) (regions : Array ByteArray) : Prop :=
  ∃ (args : Slots) (added : Array ByteArray) (stop : Machine.Stop) (final : Memory),
    Arguments records decl.args xs e.program.byteData.size args.toList added ∧
    Scheduler.callable e.program e.proc args policy fuel {regions := e.program.byteData.map ByteArray.mk ++ added} = .ok (stop,final) ∧
    Reported e.program decl stop final report regions

theorem Parameters.observed {e : Vive.Core.HostEntry} {report : RunReport} (same : Parameters rs d e.program.records e.proc.decl)
    (made : prepareHostEntry p name = .ok e) :
    runHostObserved p name xs fuel policy = .ok (report,regions) ↔ DeclaredRun rs d e xs fuel policy report regions := by
  rw [(Prepared.checked made).invokes]
  constructor
  · rintro ⟨args,initial,stop,final,⟨assets,values,rfl⟩,done,out⟩
    exact ⟨args,assets,stop,final,same.arguments.mpr values,done,same.reverse.report out⟩
  rintro ⟨args,assets,stop,final,values,done,out⟩
  exact ⟨args,_,stop,final,⟨assets,same.arguments.mp values,rfl⟩,done,same.report out⟩

theorem file_observation_iff (src : Vive.Compiler.fromFiles files cfg = .ok p)
    (root : p.findProc? name = some q) (local_ : q.decl.nativeLeaf = none) (made : prepareHostEntry p name = .ok e) :
    runHostObserved p name xs fuel policy = .ok (report,regions) ↔ DeclaredRun p.records q.decl e xs fuel policy report regions :=
  (file_parameters src root local_ made).observed made

end ViveProofs.HostEntry
