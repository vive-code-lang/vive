-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! Read the physical storage required by an instruction through at most one shared reference. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

/-- Operand families consumed by the storage primitives. -/
inductive StorageRead
  | words | buffer | indexed | slice | cursor | length | reserve | release | exchange | cell | window | variant (borrowed : Bool)

def StorageRead.accepts (indirect : Bool) (k : Layout) : StorageRead → Bool
  | .words => (k matches .owner) || (!indirect && (k matches .span))
  | .buffer => (k matches .buffer _ | .cell _)
  | .indexed => (k matches .indexed _)
  | .slice => !indirect && (k matches .slice _)
  | .cursor => !indirect && (k matches .cursor _)
  | .length => (k matches .owner | .product _ | .buffer _ | .cell _ | .cursor _) ||
      (!indirect && (k matches .span | .bytes | .slice _))
  | .reserve => !indirect && (k matches .owner | .buffer _ | .indexed _)
  | .release => !indirect && (k matches .buffer _ | .indexed _)
  | .exchange => !indirect && (k matches .product _ | .arrayPrefix .. | .buffer _)
  | .cell => (k matches .product _ | .buffer _ | .cell _ | .indexed _) ||
      (!indirect && (k matches .slice _))
  | .variant borrowed => indirect == borrowed && (k matches .choice _)
  | .window => (k matches .product _ | .buffer _ | .cell _ | .cursor _) ||
      (!indirect && (k matches .slice _))

/-- A definitely present slot whose storage kind the operation can read. -/
def StorageOperand (rs : List Record) (a : Facts) (i : Nat) (want : StorageRead) : Prop :=
  (a[i]!.kind.any fun
    | .reference t => want.accepts true (layout rs t)
    | k => want.accepts false k) = true

instance (rs a i want) : Decidable (StorageOperand rs a i want) := by
  unfold StorageOperand
  infer_instance

theorem Matches.storage (seen : Matches rs args a s) (operand : StorageOperand rs a i want) :
    ∃ (indirect : Bool) (k : Layout) (v : Value), want.accepts indirect k ∧ Shaped rs k v ∧
      liveAt s i = .ok (if indirect then .reference v else v) := by
  unfold StorageOperand at operand
  cases kind : a[i]!.kind <;> simp only [kind, Option.any_none, Option.any_some] at operand
  · contradiction
  rename_i k
  obtain ⟨v, read, shape⟩ := seen.operand (.inr kind)
  cases k <;> try exact ⟨false, _, _, operand, shape, read⟩
  cases shape with
  | reference item => exact ⟨true, _, _, operand, item, read⟩

theorem Matches.words (seen : Matches rs args a s) (operand : StorageOperand rs a i .words) :
    ∃ xs, readWords s i = .ok xs := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases b <;> cases shape <;> try contradiction
  all_goals simp [readWords, h, bind, Except.bind, pure, Except.pure]

theorem Matches.buffer (seen : Matches rs args a s) (operand : StorageOperand rs a i .buffer) :
    ∃ cap xs, readBuffer s i = .ok (cap, xs) := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases b <;> cases shape <;> try contradiction
  all_goals simp [readBuffer, h, bind, Except.bind, pure, Except.pure]

theorem Matches.indexed (seen : Matches rs args a s) (operand : StorageOperand rs a i .indexed) :
    ∃ count xs, readIndexed s i = .ok (count, xs) := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases b <;> cases shape <;> try contradiction
  all_goals simp [readIndexed, h, bind, Except.bind, pure, Except.pure]

theorem Matches.length (seen : Matches rs args a s) (operand : StorageOperand rs a i .length) :
    ∃ n, readLength s i = .ok n := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases b <;> cases shape <;> try contradiction
  all_goals simp [readLength, h, bind, Except.bind, pure, Except.pure]


theorem Matches.slice (seen : Matches rs args a s) (operand : StorageOperand rs a i .slice) :
    ∃ xs, readSlice s i = .ok xs := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases b <;> cases shape <;> try contradiction
  simp [readSlice, h, bind, Except.bind, pure, Except.pure]

theorem Matches.cursor (seen : Matches rs args a s) (operand : StorageOperand rs a i .cursor) :
    ∃ cap cursor, readCompact s i = .ok (cap, cursor) := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases b <;> cases shape <;> try contradiction
  simp [readCompact, h, bind, Except.bind, pure, Except.pure]

theorem Matches.variant (seen : Matches rs args a s) (operand : StorageOperand rs a i (.variant borrowed)) :
    ∃ tag fields, variantAt s i borrowed = .ok (tag, fields) := by
  obtain ⟨b, _, _, ok, shape, h⟩ := seen.storage operand
  cases eq_of_beq (Bool.and_eq_true_iff.mp ok).1
  cases borrowed <;> cases shape <;> try contradiction
  all_goals simp [variantAt, h, bind, Except.bind, pure, Except.pure]

end Vive.Core.Reference.FrameOccupancy.Composition
