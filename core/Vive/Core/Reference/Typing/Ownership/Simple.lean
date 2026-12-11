-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Frame
import Vive.Core.Reference.Typing.Simple
import Vive.Core.Reference.FrameOccupancy.Balance

/-! The simple transfers reuse the algebra of Reference asset updates.
    A scalar or borrow carries zero units. A write of new owning
    storage requires the old slot to be vacant. -/
namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (simple Shaped layout Fact source_slot)

variable {r : Resources}

theorem light_loan (loan : t.isLoan) : disposable rs (.data (layout rs t)) := by
  cases t <;> first | contradiction | rfl | rename_i h; cases h <;> rfl

theorem owned_asset : ¬ Inert rs .owner := by
  intro h
  have held : Shaped rs (layout rs .owner) (.owner 0 #[]) := .owner
  have units := h.value (.owner 0) _ held
  simp [Asset.quota] at units

theorem buffer_asset : ¬ Inert rs (.buf t) := by
  intro h
  have held : Shaped rs (layout rs (.buf t)) (.buffer 1 #[]) := .buffer (by simp)
  have units := h.value .capacity _ held
  simp [Asset.quota] at units

theorem indexed_asset : ¬ Inert rs (.slots t) := by
  intro h
  have held : Shaped rs (layout rs (.slots t)) (.indexed 0 #[none]) := .indexed (by simp) rfl
  have units := h.value .capacity _ held
  simp [Asset.quota] at units

def written (op : Op) (i : Nat) := (.write,i) ∈ (operands op).1

theorem Realizes.write_bound (h : Realizes g f s) (types : HasOperands g op) (port : written op i) : i < f.size :=
  h.width.symm ▸ types.2.1 _ port

theorem Realizes.free_write (h : Realizes g f s) (perm : Discards g) (reads : Reads g f op)
    (port : written op i) (normal : restoresOctets op = false) (a : Asset) : a.slot s[i]! = 0 :=
  h.overwrite perm (reads.2.1 _ port).1 normal a

theorem Realizes.room (h : Realizes g f s) (perm : Discards g) (types : HasOperands g op) (reads : Reads g f op)
    (port : written op i) (normal : restoresOctets op = false) : Room s i :=
  ⟨h.size.symm ▸ h.write_bound types port, h.free_write perm reads port normal⟩

theorem storage_write (perm : Discards g) (types : HasOperands g op)
    (reads : Reads g f op) (port : written op i) (owns : ¬ Inert g.records (g.ty i))
    (normal : restoresOctets op = false) : disposable g.records (row g f)[i]! := by
  have allowed := (reads.2.1 _ port).1
  simp only [Access,normal,Bool.false_eq_true,↓reduceIte] at allowed
  rcases allowed.2 with (free | empty) | ⟨_,old⟩
  · exact (owns (perm i (types.2.1 _ port) (.inl free))).elim
  · rw [vacant_fact empty]; rfl
  · split at old
    · rename_i _ eq
      obtain ⟨inside,used⟩ := Array.getElem?_eq_some_iff.mp eq
      rw [getElem!_pos (row g f) i (by simpa [row] using inside)]
      simp only [row,Array.getElem_ofFn,Fin.getElem_fin,used]; rfl
    · contradiction

macro "write_port" : tactic => `(tactic| (unfold written; operand_facts at ⊢))

private theorem moved (h : Realizes g f s) (perm : Discards g) (types : HasOperands g (.move i j))
    (reads : Reads g f (.move i j)) (ran : runOp policy s m (.move i j) = .ok out) : Ownership.Step s m out := by
  have port : written (.move i j) j := by write_port
  have inside : j < s.size := h.size.symm ▸ h.write_bound types port
  obtain ⟨v,live,done⟩ := Result.bind_ok ran
  cases done
  have old := source_slot live
  exact preserved fun a => a.pair (inFrame old) inside types.1.1 (by simp [old,h.free_write perm reads port rfl a])

private theorem clear_cost (h : Realizes g f s) (perm : Discards g) (reads : Reads g f (.clear i))
    (ran : runOp policy s m (.clear i) = .ok out) : Ownership.Step s m out := by
  have present : (.clear,i) ∈ (operands (.clear i)).1 := by operand_facts at ⊢
  have access := (reads.2.1 _ present).1
  rcases access with off | ⟨light,_⟩
  · contradiction
  cases ran
  exact preserved fun a => a.replace (h.forgettable perm light a)

theorem Realizes.simple_cost (h : Realizes g f s) (perm : Discards g) (types : HasOperands g op) (reads : Reads g f op)
    (known : FrameOccupancy.Composition.simple d (row g f) op = some edges) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m op = .ok out) : Ownership.Step s m out := by
  have word {i} (port : written op i) (ty : g.ty i = .word) : disposable g.records (row g f)[i]! :=
    row_disposable (h.write_bound types port) (by rw [ty]; rfl)
  have bytes {i} (port : written op i) (ty : (g.ty i).isByteView) : disposable g.records (row g f)[i]! :=
    row_disposable (h.write_bound types port) (by rw [byte_layout ty]; rfl)
  have owner {i} (port : written op i) (ty : g.ty i = .owner) (norm : restoresOctets op = false) :
      disposable g.records (row g f)[i]! := storage_write perm types reads port (by rw [ty]; exact owned_asset) norm
  have seen := @Realizes.facts Resources.unrestricted _ _ _ #[] h.forget
  have shape := types.1
  cases op <;> try contradiction
  case move => exact moved h perm types reads ran
  case clear => exact clear_cost h perm reads ran
  all_goals
    refine simple_balance seen ?_ enough ran known
    dsimp only [safeOp]
  case alloc | fromWords => exact owner (by write_port) shape rfl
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
  case lendOctets => exact bytes (by write_port) (byte_of_lends shape)
  all_goals first | exact word (by write_port) shape | exact word (by write_port) shape.1

end Vive.Core.Reference.Typed
