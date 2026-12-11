-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.State
import Vive.Core.Typing.Authority
import Vive.Core.Typing.Faults

/-! Read the protocol plan independently of the data-flow proof. The
    empty fault set suffices for grant representation on ordinary
    outcomes. The fault-aware check also validates fault propagation
    and every worker's nonfaulting status. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

abbrev Faults := Std.HashSet String

private def table (p : Checked) (faults : Faults) (q : CheckedProc) :=
  (Typing.Authority.infer p q faults).val

private def failure (p : Checked) (faults : Faults) (q : CheckedProc) : Certification.Failure :=
  if q.decl.nativeLeaf.isSome && q.decl.capabilities.used then
    ⟨q.decl.name, none, "native declaration receives or returns a protocol grant"⟩
  else
    let grants := table p faults q
    let pc := (List.range q.code.size).find? fun i =>
      grants[i]?.any fun t => !decide (Typing.Authorized p q i grants faults t q.code[i]!)
    ⟨q.decl.name, pc, "cannot justify the protocol grants on all outgoing edges"⟩

private def first (p : Checked) (faults : Faults) :=
  p.procs.find? fun q => !decide (Typing.Protocols p q (table p faults q) faults)

private theorem accepts (p : Checked) (faults : Faults) :
    first p faults = none ↔ ∀ q ∈ p.procs, Typing.Protocols p q (table p faults q) faults := by
  simp [first, List.find?_eq_none]

def certifyWith (p : Checked) (faults : Faults) : Certification.Result (Plan p) :=
  match h : first p faults with
  | some q => .error (failure p faults q)
  | none => .ok ⟨table p faults,faults,(accepts p faults).mp h⟩

/-- Decide whether the graph admits any valid assignment of protocol grants. -/
def certify (p : Checked) := certifyWith p {}

theorem certify_iff : (certify p).isOk ↔ Nonempty (Plan p) := by
  constructor
  · cases certify p with
    | ok plan => exact fun _ => ⟨plan⟩
    | error _ => simp [Except.isOk, Except.toBool]
  rintro ⟨plan⟩
  have good : first p {} = none := (accepts p {}).mpr fun q h =>
    Typing.Authority.infer_iff.mpr ⟨_,Typing.Faults.narrower_grants (by simp) (plan.permits q h)⟩
  unfold certify certifyWith
  split <;> first | rfl | simp_all

private theorem assigned (read : certifyWith p faults = .ok plan) :
    plan.faulty = faults ∧ plan.atProc = table p faults := by
  unfold certifyWith at read
  split at read <;> cases read
  exact ⟨rfl,rfl⟩

private theorem inferWith (good : Plan p) :
    ∃ plan, certifyWith p good.faulty = .ok plan := by
  have success : first p good.faulty = none := (accepts p _).mpr fun q member =>
    Typing.Authority.infer_iff.mpr ⟨_,good.permits q member⟩
  unfold certifyWith
  split <;> first | exact ⟨_,rfl⟩ | simp_all

private def faultFailure (plan : Plan p) : Certification.Failure :=
  let reason := "cannot propagate the declared fault set through this grant"
  (p.procs.findSome? fun q =>
    let grants := plan.atProc q
    let bad := (List.range q.code.size).find? fun i =>
      grants[i]?.isSome && !decide (FaultRule plan.faulty q i q.code[i]!)
    bad.map fun i => Certification.Failure.mk q.decl.name (some i) reason).getD ⟨"",none,reason⟩

def certifyUnwindWith (p : Checked) (faults : Faults) :
    Certification.Result {plan : Plan p // FaultAware plan} := do
  let plan ← certifyWith p faults
  if h : FaultAware plan then return ⟨plan,h⟩
  else throw (faultFailure plan)

theorem certifyUnwindWith_iff :
    (certifyUnwindWith p faults).isOk ↔ ∃ plan : Plan p, plan.faulty = faults ∧ FaultAware plan := by
  constructor
  · intro yes
    cases h : certifyWith p faults with
    | error reason => simp [certifyUnwindWith,h,bind,Except.bind,Except.isOk,Except.toBool] at yes
    | ok plan =>
      by_cases aware : FaultAware plan
      · exact ⟨plan,(assigned h).1,aware⟩
      simp [certifyUnwindWith,h,aware,bind,Except.bind,Except.isOk,Except.toBool,throw] at yes
  · rintro ⟨other,rfl,safe⟩
    obtain ⟨plan,h⟩ := inferWith other
    obtain ⟨set,rows⟩ := assigned h
    have aware : FaultAware plan := by
      intro q member _ pc bound active ins site
      obtain ⟨context,found⟩ := Option.isSome_iff_exists.mp active
      change (plan.atProc q)[pc]? = some context at found
      rw [rows] at found
      have hit := ((Typing.Authority.infer p q other.faulty).property _ (other.permits q member)).2 pc context found
      rw [set]
      exact safe q member pc bound (by simp [hit]) ins site
    simp [certifyUnwindWith,h,aware,bind,Except.bind,Except.isOk,Except.toBool,pure,Except.pure]

/-- Check the compiler-issued fault classification against all reachable
    grant contexts. The same full set is used for parked-frame checks. -/
def certifyUnwind (p : Checked) : Certification.Result {plan : Plan p // FaultAware plan} := do
  let faults ← p.faultingProcs.mapError (Certification.Failure.mk "" none)
  certifyUnwindWith p (.ofList faults)

theorem certifyUnwind_iff : (certifyUnwind p).isOk ↔
    ∃ names, p.faultingProcs = .ok names ∧ ∃ plan : Plan p, plan.faulty = .ofList names ∧ FaultAware plan := by
  cases found : p.faultingProcs <;>
    simp [certifyUnwind,found,Except.mapError,bind,Except.bind,certifyUnwindWith_iff]
  rfl

end Vive.Core.Reference.Interleaving.Authority
