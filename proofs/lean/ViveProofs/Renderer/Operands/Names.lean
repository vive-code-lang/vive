-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Lexer
import ViveProofs.Renderer.Places
import ViveProofs.Text.Prefix

/-! Slots, numbered record fields and control labels are valid
    nonreserved identifiers of the target C reader. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (CType)
open Grammar.Lexical (Name Initial Subsequent)
open Vive.Core.Native (Emitter)

def stems := Places.stems ++ ["L"]

structure Valid (s : String) : Prop where
  name : Name s
  ok : identifier s

theorem identifier_iff : identifier s = true ↔
    CType.parse? s = none ∧ s ∉ reserved ∧ ¬ ['_','_'] <+: s.toList := by
  change ((CType.parse? s).isNone && !reserved.contains s && !"__".isPrefixOf s) = true ↔ _
  have pre : "__".isPrefixOf s ↔ ['_','_'] <+: s.toList := by
    rw [Text.isPrefixOf_eq,Text.startsWith_iff]
    exact exists_congr fun _ => eq_comm
  rw [←pre]
  simp [and_assoc]

def numbered? (s : String) := stems.any fun stem =>
  (s.toList.take stem.toList.length == stem.toList) &&
    (s.toList.drop stem.toList.length).head?.any Char.isDigit

private theorem not_reserved (ok : numbered? s) : s ∉ reserved := by
  intro hit
  have h := (by decide : ∀ r ∈ reserved, numbered? r = false) _ hit
  rw [h] at ok
  contradiction

private theorem not_type (ok : numbered? s) : CType.parse? s = none := by
  unfold CType.parse?
  split <;> first | rfl | contradiction

private theorem number (stem : String) (i : Nat) (after : String) (h : stem ∈ stems) :
    numbered? (stem ++ toString i ++ after) := by
  have num := Wire.Numeral.rendered i
  apply List.any_eq_true.mpr
  refine ⟨stem,h,?_⟩
  change (((stem.toList ++ (toString i).toList ++ after.toList).take stem.toList.length == stem.toList) &&
    ((stem.toList ++ (toString i).toList ++ after.toList).drop stem.toList.length).head?.any Char.isDigit)
  rw [List.append_assoc,List.take_left,List.drop_left,beq_self_eq_true,Bool.true_and]
  cases eq : (toString i).toList with
  | nil => exact (num.nonempty eq).elim
  | cons c cs => exact num.digits c (by rw [eq]; simp)

private theorem prefix_valid (allowed : stem ∈ stems) : Name stem ∧ ¬ ['_'] <+: stem.toList := by
  simp [stems,Places.stems] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl <;> simp [Name,Initial,Subsequent,String.toList] <;> decide

private theorem numbered_id (allowed : stem ∈ stems) (i : Nat) (tail : String) :
    identifier (stem ++ toString i ++ tail) := by
  have known := number stem i tail allowed
  refine identifier_iff.mpr ⟨not_type known,not_reserved known,?_⟩
  obtain ⟨full,no⟩ := prefix_valid allowed
  rcases stem with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  · rintro ⟨rest,eq⟩
    have same : '_' = c := (List.cons.inj eq).1
    subst c
    exact no ⟨cs,rfl⟩

theorem numbered (allowed : stem ∈ stems) (i : Nat) : Valid (stem ++ toString i) :=
  ⟨Places.numbered (prefix_valid allowed).1 i, by simpa using numbered_id allowed i ""⟩

theorem slot (e : Emitter) (allowed : stem ∈ stems) (i : Nat) : Valid (e.slotName stem i) := by
  refine ⟨Places.slot e i (prefix_valid allowed).1,?_⟩
  unfold Emitter.slotName
  dsimp only
  split
  · exact (numbered allowed i).ok
  · rw [String.append_assoc (stem ++ toString i)]
    exact numbered_id allowed i _

theorem issued_number (allowed : stem ∈ stems) (i : Nat) : numbered? (stem ++ toString i) := by
  simpa using number stem i "" allowed

theorem issued_slot (e : Emitter) (allowed : stem ∈ stems) (i : Nat) : numbered? (e.slotName stem i) := by
  unfold Emitter.slotName
  dsimp only
  split
  · exact issued_number allowed i
  · rw [String.append_assoc (stem ++ toString i)]
    exact number stem i _ allowed

theorem label (pc : Nat) : Valid (Vive.C.label pc) := numbered (by decide) pc
theorem field (n : Nat) : Valid ("f" ++ toString n) := numbered (by decide) n
theorem data : Valid "data" := ⟨by simp [Name,Initial,Subsequent,String.toList] <;> decide, identifier_iff.mpr (by decide)⟩
theorem len : Valid "len" := ⟨by simp [Name,Initial,Subsequent,String.toList] <;> decide, identifier_iff.mpr (by decide)⟩

end ViveProofs.Renderer.Operands
