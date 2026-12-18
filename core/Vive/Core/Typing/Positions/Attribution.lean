-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Assignments
import Vive.Core.Typing.Positions.Flow

/-! Whenever a value in a scoped slot carries a loan, the recorded
    source of that loan agrees with the slot’s declaration. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {i : Nat} {src : Roots} {op : Op}

def Attributed (g : Env) (f : Frame) :=
  ∀ i expected found, (g.ty i).isLoan = false → g.roots i = some expected → f[i]? = some (.loan found) → found = expected

theorem Positioned.attributed (valid : Positioned g f) : Attributed g f := by
  intro i expected found kind root loan
  have same := (valid i expected kind root ⟨_,loan,rfl⟩).1
  exact SlotState.loan.inj (Option.some.inj (loan.symm.trans same))

theorem Attributed.entry (g : Env) : Attributed g (Typing.entry g) := by
  intro i expected found _ origin read
  rw [at_entry (roots_bound origin),origin] at read
  split at read
  · exact SlotState.loan.inj (Option.some.inj read.symm)
  cases Option.some.inj read

theorem Attributed.weaken (known : Attributed g a) (incl : Fits g a b) : Attributed g b := by
  intro i expected found kind issued held
  have static := incl.position (roots_bound issued) kind ⟨_,held,rfl⟩
  exact known _ _ _ kind issued (static.trans held)

theorem Attributed.retire (known : Attributed g f) : Attributed g (Typing.retire g f op) := by
  intro i expected found kind origin read
  rw [retire_data kind] at read
  exact known _ _ _ kind origin read

theorem Positioned.retire (known : Positioned g f) : Positioned g (Typing.retire g f op) := by
  intro i expected kind origin read
  have keep := retire_data (f := f) (op := op) kind
  unfold Holds at read
  rw [keep] at read
  obtain ⟨valid,parents⟩ := known i expected kind origin read
  exact ⟨keep.trans valid,fun j mem => holds_retire.mpr (parents j mem)⟩

theorem issued_position (data_ : (g.ty i).isLoan = false) (name : g.roots i = some src) :
    issued g i other = .loan src := by
  have no : (g.ty i).isWindow = false := by cases ty : g.ty i <;> rw [ty] at data_ <;> first | rfl | contradiction
  simp [issued,name,no]

theorem write_position (data_ : (g.ty i).isLoan = false) (name : g.roots i = some src) :
    writeState g op i = .loan src := by
  unfold writeState
  simp only [name,Option.isNone_some,Bool.false_eq_true,↓reduceIte,issued_position data_ name]
  repeat' first | rfl | split | dsimp only

private theorem origin_capture (data_ : (g.ty i).isLoan = false) (name : g.roots i = some src)
    (seen : capture g d args i slot ok = some (.loan x)) : x = src := by
  unfold capture at seen
  split at seen
  · cases Option.some.inj seen
  split at seen
  · rw [issued_position data_ name] at seen
    exact SlotState.loan.inj (Option.some.inj seen.symm)
  split at seen <;> simp at seen

theorem Assignment.origin (from_ : Assignment g f op ok i v) (kind : (g.ty i).isLoan = false)
    (name : g.roots i = some src) (got : v = .loan found) : found = src := by
  cases from_ with
  | called _ h => exact origin_capture kind name (got ▸ h)
  | cleanup | clear => contradiction
  | write _ => exact SlotState.loan.inj (got.symm.trans (write_position kind name))
  | take _ => have e := takeState_empty g f op; rw [got] at e; contradiction

theorem Attributed.result (known : Attributed g f) : Attributed g (Typing.result g f op ok) := by
  intro i expected found kind origin got
  rcases result_at g f op ok i with stay | ⟨v,here,assignment⟩
  · exact known _ _ _ kind origin (stay.symm.trans got)
  exact assignment.origin kind origin (Option.some.inj (here.symm.trans got))

end Vive.Core.Typing
