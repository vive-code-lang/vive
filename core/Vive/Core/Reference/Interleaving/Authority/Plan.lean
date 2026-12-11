-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Rules
import Vive.Core.Parallel.Site

/-! Protocol grant tables and fault propagation for a checked worker graph. -/
namespace Vive.Core.Reference.Interleaving.Authority

structure Plan (p : Checked) where
  atProc : CheckedProc → Typing.Grants
  faulty : Std.HashSet String
  permits : ∀ q ∈ p.procs, Typing.Protocols p q (atProc q) faulty

def Plan.ofTyping (typed : Typing.WellTyped p name notes) (enabled : Typing.protocols p) : Plan p :=
  ⟨fun q => notes.grants.getD q.decl.name {}, notes.faulty, typed.grants enabled⟩

/-- Static fault information needed when an explicit fault retires a
    whole task: it propagates through ordinary calls, and a scheduled
    worker never faults through a sibling's active grants. -/
def FaultRule (faulty : Std.HashSet String) (q : CheckedProc) (pc : Nat) : Instr → Prop
  | .fault => q.decl.name ∈ faulty
  | .step (.call n ..) .. => n ∈ faulty → q.decl.name ∈ faulty
  | .step .joinStart .. =>
    ∀ s ∈ (Parallel.site q pc).toOption.toList, s.left.name ∉ faulty ∧ s.right.name ∉ faulty
  | _ => True

instance : Decidable (FaultRule faults q pc ins) := by unfold FaultRule; split <;> infer_instance

def FaultAware (plan : Plan p) : Prop :=
  ∀ q ∈ p.procs, let table := plan.atProc q
    ∀ i ∈ List.range q.code.size, table[i]?.isSome → ∀ ins ∈ q.code[i]?.toList, FaultRule plan.faulty q i ins

instance : Decidable (FaultAware plan) := by unfold FaultAware; infer_instance

end Vive.Core.Reference.Interleaving.Authority
