-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteRegion
import Vive.Core.Reference.HostTable
import Vive.Core.Reference.FrameOccupancy.Ready.Operands
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization
import Vive.Core.Reference.FrameOccupancy.Slices

/-! Host field and sequence access require physical layouts. Text
    comparison additionally reads two entries of the region table. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

private def field (rs : List Record) (kind : Option Layout) (j : Nat) : Bool :=
  match kind with
  | some (.reference t) => match layout rs t with
    | .product ts => j < ts.length
    | _ => false
  | _ => false

def HostOperands (rs : List Record) (row : Facts) : HostView.Op → Prop
  | .field _ src _ _ j => field rs row[src]!.kind j
  | .get _ src i => (row[src]!.kind matches some (.slice _)) ∧ WordOperand row i
  | .shareBytes _ i => (match row[i]!.kind with
    | some (.slice .octet) | some (.reference (.buf .octet)) | some (.reference (.array _ .octet))
    | some (.buffer .octet) => true
    | some (.product ts) => ts.all (· == .octet)
    | _ => false) = true
  | .table _ _ rows => ∀ i ∈ rows, row[i]!.kind = some .bytes
  | .textEq .. => False

instance (rs row op) : Decidable (HostOperands rs row op) := by
  cases op <;> unfold HostOperands <;> infer_instance

private theorem arrayOctets {ts : List Ty} {vs : List Value} (shape : Shaped rs (.product ts) (.record vs))
    (types : ts.all (· == .octet)) : ∀ cell ∈ vs.toArray, Shaped rs .octet cell := by
  cases shape with
  | product width each =>
    intro cell hit
    obtain ⟨j,bound,rfl⟩ := List.mem_iff_getElem.mp (Array.mem_toArray.mp hit)
    have at_ : j < ts.length := by rw [width]; exact bound
    apply Shaped.field (.product width each) (ty := .octet) (i := j)
    · rw [List.getElem?_eq_getElem at_,beq_iff_eq.mp ((List.all_eq_true.mp types) _ (List.getElem_mem at_))]
    · simp

theorem Matches.sharedSource (seen : Matches rs args row slots) (ok : HostOperands rs row (.shareBytes d i)) :
    ∃ v cells, liveAt slots i = .ok v ∧ SharedSource v cells ∧ (∀ item ∈ cells.array, Shaped rs .octet item) := by
  simp only [HostOperands] at ok
  split at ok <;> try contradiction
  all_goals
    obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
    cases shape
  · exact ⟨_,_,read,.slice,by rw [base_array]; assumption⟩
  · rename_i item
    cases item
    exact ⟨_,_,read,.buffer,by rw [base_array]; assumption⟩
  · rename_i item
    cases item with
    | product width each =>
      exact ⟨_,_,read,.array,by rw [base_array]; exact arrayOctets (.product width each) (by simp)⟩
  · exact ⟨_,_,read,.ownedBuffer,by rw [base_array]; assumption⟩
  · rename_i width each
    exact ⟨_,_,read,.ownedArray,by rw [base_array]; exact arrayOctets (.product width each) ok⟩

theorem Matches.runsHost (seen : Matches rs inputs row s) (ok : HostOperands rs row op) :
    ∃ out, runOp policy s mem (.host op) = .ok out := by
  cases op with
  | shareBytes d i =>
    obtain ⟨_,_,read,source,items⟩ := seen.sharedSource ok
    obtain ⟨_,packed,_⟩ := sharedOctets_exact source items
    simp [runOp,hostOp,hostResult,read,packed,bind,Except.bind,pure,Except.pure]
  | table dst home rows =>
    have live : ∀ i ∈ rows, ∃ v, liveAt s i = .ok v := by
      intro i hit
      obtain ⟨v,read,_⟩ := seen.operand (.inr (ok i hit))
      exact ⟨v,read⟩
    obtain ⟨_,read⟩ := HostTable.ready live
    exact ⟨_,HostTable.build read⟩
  | textEq => contradiction
  | field _ src _ _ j =>
    simp only [HostOperands,field] at ok
    split at ok <;> try contradiction
    rename_i t shape
    split at ok <;> try contradiction
    rename_i ts product
    obtain ⟨_,read,held⟩ := seen.operand (.inr shape)
    cases held with
    | reference item =>
      rw [product] at item
      cases item with
      | @product _ vs width _ =>
        have pos : j < vs.length := width ▸ of_decide_eq_true ok
        simp [runOp,hostOp,hostResult,read,pos,bind,Except.bind,pure,Except.pure]
  | get _ src index =>
    obtain ⟨kind,i⟩ := ok
    split at kind <;> try contradiction
    obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
    obtain ⟨value,n⟩ := seen.word i
    cases shape with
    | @slice cells _ first stop _ _ =>
      by_cases large : first + value.toNat ≥ stop <;>
        simp [runOp,hostOp,hostResult,read,n,large,bind,Except.bind,pure,Except.pure]

/-- Given byte-view operands, both region lookups are required for an
    ordinary result, even when the two declared lengths differ. -/
theorem textEq_iff {m : Memory} (left : readByteView slots i = .ok x) (right : readByteView slots j = .ok y) :
    (runOp policy slots m (.host (.textEq i j))).isOk ↔ x.region.valid m.regions ∧ y.region.valid m.regions := by
  by_cases hx : x.region.valid m.regions <;> by_cases hy : y.region.valid m.regions <;>
    simp [runOp,hostOp,hostResult,left,right,ByteRegion.get?_valid,hx,hy,bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]

end Vive.Core.Reference.FrameOccupancy.Composition
