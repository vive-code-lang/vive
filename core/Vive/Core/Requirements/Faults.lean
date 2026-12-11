-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Closure
import Vive.Core.Requirements.Duties
import Vive.Core.CallEffects.Policy
import Vive.Core.Typing.Faults

/-! The name restrictions issued by the source checker provide a
    fault policy for any table confined to its feasible instructions. -/
namespace Vive.Core.Requirements

open Typing

def Callbacks (p : Checked) := ∀ q ∈ p.procs, q.decl.callback.isSome → ¬q.LocalBody

def VisibleFaults (p : Checked) (n : Notes) :=
  ∀ q ∈ p.procs, ∀ pc, n.active q.decl.name pc → q.code[pc]? = some .fault → q.excludesExplicitFault = false

theorem issued_policy {p : Checked} (read_ : p.callRestrictions [] .noFault = .ok r)
    (visit : Visits p n) (cb : Callbacks p) (explicit_ : VisibleFaults p n) :
    Faults.Policy p n r.blocked := by
  have closed := (Checked.restrictions_closed read_).2
  constructor
  · intro q h has
    apply Decidable.byContradiction
    intro outside
    have ok := (closed q h outside).1
    exact (Bool.false_ne_true ((CallPolicy.native_fault_excluded ok).symm.trans has))
  · rintro q h ⟨name,ts⟩ at_ used
    apply Decidable.byContradiction
    intro outside
    obtain ⟨_,calls,got,free⟩ := closed q h outside
    have hit := Option.mem_toList.mp at_
    have invoked : q.Invokes name ts := .inr ⟨cb q h (Option.isSome_iff_exists.mpr ⟨_,hit⟩),hit⟩
    exact free _ ((CheckedProc.callSites_iff got).mpr invoked) used
  intro q h pc ins declared active read fault
  apply Decidable.byContradiction
  intro outside
  obtain ⟨ok,calls,got,free⟩ := closed q h outside
  have local_ : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using declared
  have atPC := visit q h pc local_ active (Array.getElem?_eq_some_iff.mp read).choose
  have actual (isFault : ins = .fault) := explicit_ q h pc active (isFault ▸ read)
  obtain ⟨_,_,invoked,excluded⟩ := CallPolicy.faulting_callee ok local_ atPC read actual fault
  exact free _ ((CheckedProc.callSites_iff got).mpr invoked) (Std.HashSet.mem_iff_contains.mpr excluded)

theorem named_policy {p : Checked} (reported : p.faultingProcs = .ok names)
    (visit : Visits p n) (cb : Callbacks p) (explicit_ : VisibleFaults p n) :
    Faults.Policy p n (.ofList names) := by
  rw [Checked.faultingProcs_eq] at reported
  obtain ⟨r,issued,done⟩ := Result.bind_ok reported
  cases Except.ok.inj done
  rw [←(Checked.restrictions_closed issued).1]
  exact issued_policy issued visit cb explicit_

theorem Inference.report (r : Inference p [] seeds table) :
    p.faultingProcs = .ok r.faults.names ∧ r.faults.blocked = .ofList r.faults.names := by
  refine ⟨?_,(Checked.restrictions_closed r.effects).1⟩
  rw [Checked.faultingProcs_eq,r.effects]; rfl

/-- The least active fault set justifies all retained-slot disposals.
    Active instructions need only be feasible; syntactically present
    instructions outside the table do not contribute obligations. -/
theorem Inference.collected (r : Inference p [] seeds table) (plain : p.methods = [])
    (visit : Visits p n) (cb : Callbacks p) (explicit_ : VisibleFaults p n)
    (growth : Nominals.Admitted p.records) (hdr : ∀ q ∈ p.procs, Header p.records q)
    (chosen : Faults.collect p n = .ok n.faulty) :
    Faults.Policy p n n.faulty ∧ Contracts.Authorizes p.records (Contracts.roots p n declaredUses Typing.needs) := by
  obtain ⟨policy,smallest⟩ := Faults.collected chosen
  exact ⟨policy,r.authorizes_needs growth hdr visit (r.settled plain (smallest _ (issued_policy r.effects visit cb explicit_)))⟩

end Vive.Core.Requirements
