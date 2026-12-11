-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Leaves

/-! Lexical occurrences of structural keys in resolved source programs. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

/-- Spellings expanded before or during specialization. -/
def heads := ["dispatch","taildispatch","match call","stage","ref.eq","ref.cmp","value.eq","ref.hash","value.hash","value.cmp"]

/-- A command with a structural spelling is an ordinary `value.cmp`
    whose left operand is already known to have word type. -/
def Ground (word : String → Prop) (words : List String) :=
  words.headD "" ∈ heads → ∃ out a b rest, words = "value.cmp" :: out :: a :: b :: rest ∧ word a

variable {word : String → Prop}

theorem Ground.concrete (g : Ground word ("value.cmp" :: out :: a :: b :: rest)) : word a := by
  obtain ⟨_,_,_,_,eq,h⟩ := g (by simp [heads])
  cases eq
  exact h

theorem Ground.mono (g : Ground word words) (convert : ∀ name, word name → need name) : Ground need words := by
  intro cond
  obtain ⟨d,a,b,rest,eq,h⟩ := g cond
  exact ⟨d,a,b,rest,eq,convert _ h⟩

theorem Ground.plain (fresh : words.headD "" ∉ heads) : Ground word words := fun h => (fresh h).elim

theorem Ground.order (ready : word a) : Ground word ("value.cmp" :: out :: a :: b :: rest) :=
  fun _ => ⟨_,_,_,_,rfl,ready⟩

def WordAt (scope : OperandScope) (name : String) := ∀ i, scope.index name = .ok i → (scope.slot i).ty = .word

private theorem property {perform : Nat → Nat → Op} (made : storageProperty t f = some perform) : LocalOp (perform i j) := by
  unfold storageProperty at made
  split at made <;> cases made <;> rfl

private theorem place : LocalOp (Op.readPlace dst src ty path) := by
  unfold Op.readPlace
  repeat' first | rfl | split

private theorem comparing (cmp : WordAt d a) : Ensures LocalOp (do
    let j ← d.index a
    let t := (d.slot j).ty
    Requirements.Property.key.check records t
    let k ← d.typed b t
    if t == .word then return .bin .order (← d.typed out .word) (.reg j) (.reg k)
    return .compareKeys (← d.typed out .word) j k) := by
  apply ensures_bind.mpr
  intro j hit
  simp only [cmp _ hit,beq_self_eq_true,if_true]
  ordinaryResult

private theorem keyed (rows : Ground (WordAt d) (words ++ suffix)) : Ensures LocalOp (resolveKeyOp p d words) := by
  unfold resolveKeyOp
  dsimp only []
  split
  all_goals first
    | solve | simp [Ground,heads] at rows
    | exact comparing rows.concrete
    | exact ensures_throw _

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem ordinary (rows : Ground (WordAt d) (words ++ suffix)) : Ensures LocalOp (resolveOrdinaryOp p d words) := by
  sectionCases resolveOrdinaryOp using
    simp only [malformedInstruction,ensures_throw,keyed rows,Specialization.word,storage]
  case pack | unpack => exact product
  case inject | «case» => exact variant
  case view_open | view_int_bytes => unfold openView; ordinaryResult
  all_goals ordinaryResult
  all_goals first | exact place | exact property (by assumption)

theorem Ground.resolve (rows : Ground (WordAt d) (words ++ suffix)) : Ensures LocalOp (resolveOp p d words) := by
  unfold resolveOp
  repeat' first
    | simp only [pure_bind,bind_pure,Specialization.integer,Specialization.lane,Specialization.float,ordinary rows]
    | split
    | exact ensures_throw _
  all_goals ordinaryResult

end ViveProofs.Execution.Specialization
