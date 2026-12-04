-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Copies
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.OperandTypes.Floating
import Vive.Core.Check.Permissions

/-! The lexical resolver checks the permission at the point where
    a copy or a value projection is issued. -/
namespace Vive.Core.Check.OperandScope
open Result

local macro "sources" : tactic => `(tactic| (
  try simp only [bind_assoc,pure_bind]
  repeat' readStep
  all_goals repeat' first | exact True.intro | split
))

private theorem integer_ : Ensures (Copies g) (resolveInteger d fn dst inputs) := by
  unfold resolveInteger
  sources

private theorem lane_ : Ensures (Copies g) (resolveLane d dst op inputs) := by
  unfold resolveLane
  sources

private theorem scalar_ (m : Matched d g) : Ensures (Copies g) (resolveScalar d name dst inputs) := by
  unfold resolveScalar
  split
  case' isTrue =>
    split <;> try exact ensures_throw _
    apply through m.floating
    rintro ⟨i,p⟩ _
  case' isFalse =>
    apply through m.floating
    rintro ⟨i,p⟩ _
    tokenCases
  all_goals sources

set_option maxHeartbeats 0 in
private theorem sparse_ : Ensures (Copies g) (resolveSparseOp rs d words) := by
  opcodeCases resolveSparseOp
  case fallback => exact ensures_throw _
  all_goals sources

set_option maxHeartbeats 0 in
private theorem buffer_ : Ensures (Copies g) (resolveBufferOp d words) := by
  opcodeCases resolveBufferOp
  case fallback => exact ensures_throw _
  all_goals sources

private theorem storage_ : Ensures (Copies g) (resolveStorageOp rs d words) := by
  unfold resolveStorageOp
  split
  · simpa using sparse_
  apply through buffer_
  intro op ok
  split <;> simp only [ensures_bind,ensures_pure] <;> intros <;> exact ok

private theorem word_ : Ensures (Copies g) (resolveWordOp p d words) := by
  opcodeCases resolveWordOp
  all_goals repeat' first | simp only [storage_] | split
  all_goals sources

private theorem key_or_word : Ensures (Copies g) (resolveKeyOrWordOp p d words) := by
  opcodeCases resolveKeyOrWordOp
  case fallback => exact word_
  all_goals sources

private theorem allowed (lookup : SameLookup rs ts) :
    Ensures (fun _ => Requirements.Valid ts .copy ty) (Requirements.Property.duplicate.check rs ty) := by
  unfold Requirements.Property.check
  split
  · apply (ensures_pure _).mpr
    change (ty.useParams ts .duplicate).isSome
    rw [←lookup.uses]
    assumption
  exact ensures_throw _

private theorem storage_property {read : Nat → Nat → Op} (get : storageProperty ty field = some read) : Copies g (read d s) := by
  unfold storageProperty at get
  split at get <;> cases get <;> exact True.intro

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem ordinary (m : Matched d g) (lookup : SameLookup p.records g.records) :
    Ensures (Copies g) (resolveOrdinaryOp p d words) := by
  opcodeCases resolveOrdinaryOp
  case fallback => exact key_or_word
  case pack | unpack => unfold resolveProduct; sources
  case inject | «case» => unfold resolveVariant; sources
  case dup | borrow_place | read_place | ref_u8 | ref_word =>
    try simp only [bind_assoc,pure_bind]
    repeat' readStep
      (OperandScope.typed => apply through m.checkedTyped; rintro _ ⟨_,_⟩)
      (Requirements.Property.check => apply through (allowed lookup); intro _ _)
    all_goals try simp only [m.ty] at *
    all_goals first
      | exact True.intro
      | (apply storage_property; assumption)
      | (apply copies_place; first | assumption | (simp_all <;> rfl))
  all_goals sources

theorem Matched.copies (m : Matched d g) (lookup : SameLookup p.records g.records) :
    Ensures (Copies g) (resolveOp p d words) := by
  unfold resolveOp
  repeat' first
    | simp only [pure_bind,bind_pure,integer_,lane_,scalar_ m,ordinary m lookup]
    | split
  all_goals sources

end Vive.Core.Check.OperandScope
