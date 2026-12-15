-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready
import Vive.Core.Reference.FrameOccupancy.Composition.Sites
import Vive.Core.Reference.Machine

/-! Check the operands of scheduled instructions against their physical flow rows. -/
namespace Vive.Core.Reference.Interleaving.Runnable

open FrameOccupancy.Composition

def BankOperands (row : Facts) : IR.Bank → Prop
  | .save bank word => bank < row.size ∧ WordOperand row word
  | .restore dst bank => dst < row.size ∧ bank < row.size
  | .copy d off s start count => row[d]!.fits .owner ∧ row[s]!.fits .owner ∧
      WordOperand row off ∧ WordOperand row start ∧ WordOperand row count
  | .views slot _ => row[slot]!.fits .owner
  | .cleanup => True

instance (row op) : Decidable (BankOperands row op) := by cases op <;> unfold BankOperands <;> infer_instance

private def resolveWorkers (p : Checked) (q : CheckedProc) (pc : Nat) : Result Unit := do
  let site ← Parallel.site q pc
  let _ ← Machine.findProc p site.left.name
  let _ ← Machine.findProc p site.right.name
  return ()

private def readsPayload (row : Facts) : Vive.Std.ProtocolOp Nat → Prop
  | .sendWord _ i => WordOperand row (.reg i)
  | _ => True

private instance (row op) : Decidable (readsPayload row op) := by
  unfold readsPayload; split <;> infer_instance

def Operands (p : Checked) (q : CheckedProc) (pc : Nat) (row : Facts) : Op → Prop
  | .joinStart => (resolveWorkers p q pc).isOk
  | .call name _ xs ws => (Machine.findProc p name).isOk ∧ WindowsReady row xs ws
  | .protocol op => readsPayload row op
  | .bank op => BankOperands row op
  | .choice => True
  | op => Ready p.records row op

private instance (p q pc row op) : Decidable (Operands p q pc row op) := by
  unfold Operands; split <;> infer_instance

private def operandsAt (p : Checked) (q : CheckedProc) (pc : Nat) (row : Facts) : Instr → Bool
  | .step op .. => decide (Operands p q pc row op)
  | _ => true

private abbrev Site (p : Checked) (q : CheckedProc) (rows : Rows) (i : Fin q.code.size) :=
  (state rows i).size = q.decl.slots.length → operandsAt p q i (factsAt p.records q.decl rows i) q.code[i]

private abbrev Body (src : Program) (p : Checked) (q : CheckedProc) :=
  ∀ rows ∈ (Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p)).toOption.toList,
    ∀ i, Site p q rows i

/-- A hosted activation supplies a resolved procedure and a full flow
    row. These are the sites where the scheduler needs operand proofs. -/
def Plan (src : Program) (p : Checked) (names : List String) :=
  ∀ name ∈ names, ∀ q ∈ (p.findProc? name).toList, Body src p q

instance (src p names) : Decidable (Plan src p names) := by unfold Plan; infer_instance

private def checkRows (p : Checked) (name : String) (q : CheckedProc) (rows : Rows) :
    Certification.Result (PLift (∀ i, Site p q rows i)) := do
  let slots := q.decl.slots.toArray
  let read := Check.Ordinals.ofArray q.decl slots rfl
  let ⟨facts,agree⟩ := indexedFacts p.records q.decl rows read
  Certification.indices (P := Site p q rows) fun i => do
    if live : (state rows i).size = slots.size then
      if valid : operandsAt p q i (facts i) q.code[i] then return ⟨fun _ => agree ▸ valid⟩
      throw ⟨name,some i,"the current flow facts do not establish all scheduler operands"⟩
    else return ⟨fun same => (live (by simpa [slots] using same)).elim⟩

private def checkBody (src : Program) (analysis : Thunk (FlowPlan p)) (name : String) (q : CheckedProc) :
    Certification.Result (PLift (Body src p q)) := do
  if empty : q.code.size = 0 then return ⟨by intro _ _ i; have := i.isLt; omega⟩
  let plan := analysis.get
  let sites ← Certification.all (checkRows p name q)
    (Check.flowStates src q.decl q.code plan.total plan.calls).toOption.toList
  return ⟨by unfold Body; rw [← plan.calls_eq,← plan.total_eq]; exact sites.down⟩

def check (src : Program) (p : Checked) (names : List String) : Certification.Result (PLift (Plan src p names)) :=
  let plan := Thunk.mk fun _ => FlowPlan.infer p
  Certification.all (fun name => Certification.all (checkBody src plan name) (p.findProc? name).toList) names

theorem Plan.operands (ok : Plan src p names) (known : name ∈ names) (found : p.findProc? name = some q)
    (flow : Check.flowStates src q.decl q.code p.withoutErr (CallFrame.infer p) = .ok rows)
    (full : (state rows pc).size = q.decl.slots.length) (site : q.code[pc]? = some (.step op y n)) :
    Operands p q pc (factsAt p.records q.decl rows pc) op := by
  obtain ⟨inside,hit⟩ := Array.getElem?_eq_some_iff.mp site
  have all := ok name known q (by rw [found]; simp)
  have ready := all rows (by simp [flow,Except.toOption]) ⟨pc,inside⟩ full
  simpa only [Fin.getElem_fin,hit,operandsAt,decide_eq_true_eq] using ready

end Vive.Core.Reference.Interleaving.Runnable
