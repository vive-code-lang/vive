-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Operands
import Vive.Core.Reference.FrameOccupancy.Arena.Certificate
import Vive.Core.Reference.Interleaving.HostProfile

/-! Check arena operands under either reservation model. -/
namespace Vive.Core.Reference.Ownership.Arena
open FrameOccupancy.Composition (Facts Rows factsAt state indexedFacts outputs FlowPlan)
open Interleaving

namespace Linear

def Local (records : List Record) (d : Proc) :=
  ∀ i ∈ registers d, d.args.length ≤ i →
    (d.locals[i - d.args.length]?).any (·.byteSource.isNone) ∧
    (outputs records d true)[i]! = .vacant ∧ (outputs records d false)[i]! = .vacant

instance : Decidable (Local rs d) := by unfold Local; infer_instance

end Linear

/-- Routing applies to every site. Operand checks use the frame only
    where the flow analysis supplies a full row. -/
structure OperandRules (p : Checked) where
  connected : CheckedProc → Nat → Instr → Bool
  safe : CheckedProc → Nat → Facts → Instr → Bool
  routeGap : Instr → String
  operandGap : Proc → Instr → String

namespace OperandRules
variable {p : Checked}

abbrev Site (rule : OperandRules p) (q : CheckedProc) (rows : Rows) (i : Fin q.code.size) :=
  rule.connected q i q.code[i] ∧
    ((state rows i).size = (state rows 0).size → rule.safe q i (factsAt p.records q.decl rows i) q.code[i])

def Accepted (rule : OperandRules p) (q : CheckedProc) (rows : Rows) :=
  Linear.Local p.records q.decl ∧ ∀ i, rule.Site q rows i

instance (rule : OperandRules p) : Decidable (rule.Accepted q rows) := by
  unfold Accepted; infer_instance

abbrev Covered (rule : OperandRules p) (src : Program) (q : CheckedProc) :=
  (q.decl.nativeLeaf.isNone → ∃ rows, Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p) = .ok rows ∧
    rule.Accepted q rows) ∧ (q.decl.nativeLeaf.isSome → Linear.registers q.decl = [])

private def checkProc (rule : OperandRules p) (src : Program) (plan : FlowPlan p)
    (q : CheckedProc) : Result (PLift (rule.Covered src q)) := do
  if body : q.decl.nativeLeaf.isNone then
    match flow : Check.flowStates src q.decl q.code plan.total plan.calls with
    | .error why => throw why
    | .ok rows =>
      if locals : Linear.Local p.records q.decl then
        let read := Check.Ordinals.ofArray q.decl q.decl.slots.toArray rfl
        let ⟨facts,agree⟩ := indexedFacts p.records q.decl rows read
        let sites ← Certification.indices (P := rule.Site q rows) fun i => do
          let ins := q.code[i]
          if route : rule.connected q i ins then
            if live : (state rows i).size = (state rows 0).size then
              if ok : rule.safe q i (facts i) ins then return ⟨route,fun _ => agree ▸ ok⟩
              throw s!"{q.decl.name}:{i.val}: {rule.operandGap q.decl ins}"
            else return ⟨route,fun same => (live same).elim⟩
          throw s!"{q.decl.name}:{i.val}: {rule.routeGap ins}"
        return ⟨fun _ => ⟨rows,plan.calls_eq ▸ plan.total_eq ▸ flow,locals,sites.down⟩,by simp_all⟩
      throw s!"{q.decl.name}:a local arena operand may survive return"
  else if empty : Linear.registers q.decl = [] then return ⟨fun bad => (body bad).elim,fun _ => empty⟩
  else throw s!"{q.decl.name}: provider takes an arena operand"

def Valid (rule : OperandRules p) (c : Arena.Certificate src p entry) :=
  ∀ q, Hosted.Registered p c.names q → rule.Covered src q

def check (rule : OperandRules p) (c : Arena.Certificate src p entry) :
    Result (PLift (rule.Valid c)) := do
  let all ← Certification.all (rule.checkProc src (.infer p)) p.procs
  return ⟨by
    rintro q ⟨_,_,found⟩
    exact all.down q (List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found))⟩

end OperandRules
end Vive.Core.Reference.Ownership.Arena
