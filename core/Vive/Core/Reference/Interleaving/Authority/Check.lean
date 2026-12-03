-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.State
import Vive.Core.Typing.Authority
import Vive.Core.Typing.Faults

/-! Read the protocol plan independently of the data-flow proof. The
    minimal fault set suffices for grant representation on ordinary
    outcomes. A faulting stop carries no promised ordinary exit grants. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

private def table (p : Checked) (q : CheckedProc) :=
  (Typing.Authority.infer p q {}).val

private def failure (p : Checked) (q : CheckedProc) : Typing.Failure :=
  if q.decl.nativeLeaf.isSome && q.decl.capabilities.used then
    ⟨q.decl.name, none, "native declaration receives or returns a protocol grant"⟩
  else
    let grants := table p q
    let pc := (List.range q.code.size).find? fun i =>
      grants[i]?.any fun t => !decide (Typing.Authorized p q i grants {} t q.code[i]!)
    ⟨q.decl.name, pc, "cannot justify the protocol grants on all outgoing edges"⟩

private def first (p : Checked) :=
  p.procs.find? fun q => !decide (Typing.Protocols p q (table p q) {})

private theorem accepts (p : Checked) :
    first p = none ↔ ∀ q ∈ p.procs, Typing.Protocols p q (table p q) {} := by
  simp [first, List.find?_eq_none]

/-- Decide whether the graph admits any valid assignment of protocol grants. -/
def certify (p : Checked) : Except Typing.Failure (Plan p) :=
  match h : first p with
  | some q => .error (failure p q)
  | none => .ok ⟨table p,{},(accepts p).mp h⟩

theorem certify_iff : (certify p).isOk ↔ Nonempty (Plan p) := by
  constructor
  · cases certify p with
    | ok plan => exact fun _ => ⟨plan⟩
    | error _ => simp [Except.isOk, Except.toBool]
  rintro ⟨plan⟩
  have good : first p = none := (accepts p).mpr fun q h =>
    Typing.Authority.infer_iff.mpr ⟨_,Typing.Faults.narrower_grants (by simp) (plan.permits q h)⟩
  unfold certify
  split <;> first | rfl | simp_all

end Vive.Core.Reference.Interleaving.Authority
