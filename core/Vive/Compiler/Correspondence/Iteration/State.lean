-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Order

namespace Vive.Compiler.Correspondence.Iteration
open Core.IR.Arg (onRegister)
open Core Reference Frame Frame.Order

def RowPhase.holds (r : Range) (row : Row) (s : Slots) (cursor : Cursor) : RowPhase → Prop
  | .lower => ∃ key, readArg s r.first = .ok key ∧ readArg s (.reg r.index) = .ok key
  | .successor => ∃ key x, readArg s r.first = .ok key ∧ readArg s (.reg r.index) = .ok x ∧
      row.offsets.words[key.toNat]? = some x
  | .upper => ∃ key x, readArg s r.first = .ok key ∧ readArg s (.reg r.index) = .ok x ∧
      row.offsets.words[key.toNat]? = some x ∧ readArg s (.reg r.limit) = .ok (key+1)
  | .fetch => ∃ i upper, readArg s (.reg r.index) = .ok i ∧ readArg s (.reg r.limit) = .ok upper ∧
      i < upper ∧ cursor = .binding i.toNat upper.toNat ∧ readArg s (.reg row.dst) = .ok i

/-- A test can execute only if the captured upper bound contains a word.
    After entering the body, both words and the strict inequality are known. -/
def Range.tracks (r : Range) (phase : Phase) (s : Slots) (cursor : Cursor) : Prop :=
  match phase with
  | .outside => True
  | .ready => ∀ upper, readArg s (.reg r.limit) = .ok upper →
      ∃ i, readArg s (.reg r.index) = .ok i ∧ cursor = .test i.toNat upper.toNat
  | .binding => ∃ i upper, readArg s (.reg r.index) = .ok i ∧
      readArg s (.reg r.limit) = .ok upper ∧ i < upper ∧ cursor = .binding i.toNat upper.toNat
  | .running => ∃ i upper, readArg s (.reg r.index) = .ok i ∧
      readArg s (.reg r.limit) = .ok upper ∧ i < upper ∧ cursor = .inside i.toNat upper.toNat

  | .row point => ∀ row, r.row = some row → point.holds r row s cursor

variable {r : Range}

theorem stableArg (step : Performs g dec policy s op sample ok t) (held : onRegister (Homes.stable op) arg) :
    readArg t arg = readArg s arg := by
  cases arg with
  | lit _ => rfl
  | reg _ => exact stableWord step held

theorem Range.tracks_stable (inv : r.tracks phase s cursor)
    (step : Performs g dec policy s op sample ok t) (h : r.stableAt op phase) : r.tracks phase t cursor := by
  obtain ⟨kept,extra⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨index,bound⟩ := Bool.and_eq_true_iff.mp kept
  cases phase <;> simp only [Range.tracks,stableWord step index,stableWord step bound] <;> try exact inv
  case row pending =>
    intro row found
    simp only [found,Option.all_some] at extra
    obtain ⟨key,visible⟩ := Bool.and_eq_true_iff.mp extra
    specialize inv row found
    cases pending <;> simp only [RowPhase.holds,stableArg step key,stableWord step index,
      stableWord step bound,stableWord step visible] <;> exact inv

theorem Valid.local_keeps (valid : Valid r p width) (inserted : allowed p.script pc op) : r.stableAt op phase := by
  obtain ⟨_,_,_,_,_,_,_,idx,bound⟩ := valid.reserved
  have keeps : r.stable op := Bool.and_eq_true_iff.mpr ⟨privateSlot.stable idx inserted,privateSlot.stable bound inserted⟩
  cases phase <;> simp only [Range.stableAt,keeps,Bool.true_and]
  case row pending =>
    cases h : r.row with
    | none => simp
    | some row =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dst,src⟩ := valid.rows row (by simp [h])
      have held : onRegister (Homes.stable op) r.first := by
        cases key : r.first with
        | lit _ => rfl
        | reg i => rw [key] at src; exact privateSlot.stable src inserted
      simp [held,privateSlot.stable dst inserted]

end Vive.Compiler.Correspondence.Iteration
