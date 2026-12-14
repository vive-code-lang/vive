-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Frame
import Vive.Core.Reference.Typing.Simple

/-! Typed write permissions account for the assets a primitive
    replaces in the active frame. -/
namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout)

variable {r : Resources}

theorem light_loan (loan : t.isLoan) : disposable rs (.data (layout rs t)) := by
  cases t <;> first | contradiction | rfl | rename_i h; cases h <;> rfl

def written (op : Op) (i : Nat) := (.write,i) ∈ (operands op).1

theorem Realizes.write_bound (h : Realizes g f s) (types : HasOperands g op) (port : written op i) : i < f.size :=
  h.width.symm ▸ types.2.1 _ port

theorem Realizes.free_write (h : Realizes g f s) (perm : Discards g) (reads : Reads g f op)
    (port : written op i) (normal : restoresLoan op = false) (a : Asset) : a.slot s[i]! = 0 :=
  h.overwrite perm (reads.2.1 _ port).1 normal a

theorem Realizes.room (h : Realizes g f s) (perm : Discards g) (types : HasOperands g op) (reads : Reads g f op)
    (port : written op i) (normal : restoresLoan op = false) : Room s i :=
  ⟨h.size.symm ▸ h.write_bound types port, h.free_write perm reads port normal⟩

theorem Transfer.balance (h : Transfer g f s m op out) (st : Realizes g f s) (perm : Discards g)
    (types : HasOperands g op) (reads : Reads g f op) (plain : restoresLoan op = false)
    (enough : Asset.capacity.frame s ≤ m.held) : Ownership.Step s m out := by
  obtain ⟨_,_,step⟩ := h
  exact step.cost ⟨fun _ port => st.room perm types reads port plain,enough⟩

macro "write_port" : tactic => `(tactic| (unfold written; operand_facts at ⊢))

theorem Realizes.simple_cost (h : Realizes g f s) (perm : Discards g) (types : HasOperands g op) (reads : Reads g f op)
    (known : FrameOccupancy.Composition.simple d (row g f) op = some edges) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  have word {i} (port : written op i) (ty : g.ty i = .word) : disposable g.records (row g f)[i]! :=
    row_disposable (h.write_bound types port) (by rw [ty]; rfl)
  have bytes {i} (port : written op i) (ty : (g.ty i).octetCarrier.isByteView) : disposable g.records (row g f)[i]! :=
    row_disposable (h.write_bound types port) (by rw [octet_layout ty]; rfl)
  have shape := types.1
  have result := FrameOccupancy.Composition.simple_sound (h.facts (args := #[])) ran known (h.windowRegion shape)
  refine result.cost ⟨?_,enough⟩
  cases op <;> try contradiction
  case alloc | fromWords => exact h.room perm types reads (by write_port) rfl
  case move => exact ⟨shape.1,h.room perm types reads (by write_port) rfl⟩
  case clear i =>
    have present : (.clear,i) ∈ (operands (.clear i)).1 := by operand_facts at ⊢
    rcases (reads.2.1 _ present).1 with off | ⟨light,_⟩
    · contradiction
    exact h.forgettable perm light
  all_goals dsimp only [Ports,safeOp]
  case releaseEmpty =>
    have src := sources reads
    operand_facts at src
    rw [src]
    simp only [Typing.Shape] at shape
    split at shape <;> first | contradiction | rename_i _ eq; rw [eq]; rfl
  case lookup =>
    have src := sources reads
    operand_facts at src
    change g.ty _ = .word at shape
    rw [src,shape]
    rfl
  case endLoans =>
    have ports := types.2.1
    operand_facts at ports
    apply List.all_eq_true.mpr
    intro i hit
    exact row_disposable (by rw [h.width]; exact ports i hit) (light_loan (shape i hit).2)
  case divmod => exact Bool.and_eq_true_iff.mpr ⟨word (by write_port) shape.1,word (by write_port) shape.2.1⟩
  case openWindow w =>
    apply bytes _ shape.2.1
    obtain ⟨_,_,_,_,series⟩ := w
    cases series <;> write_port <;> simp [Option.mapM,StateT.run_bind,StateT.run_pure,recordArg_run]
  all_goals first | exact word (by write_port) shape | exact word (by write_port) shape.1

end Vive.Core.Reference.Typed
