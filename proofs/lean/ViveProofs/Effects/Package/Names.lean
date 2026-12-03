-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import ViveProofs.Text.UTF8

/-! The physical package key is a triple of UTF-8 strings. A byte
    contributes two hexadecimal digits, and each component starts
    after an underscore outside the digit alphabet. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package (memberName)

private def digit (n : Nat) := Char.ofNat "0123456789abcdef".toUTF8[n]!.toNat
private def high (b : UInt8) := digit (b.toNat / 16)
private def low (b : UInt8) := digit (b.toNat % 16)
private def hex (b : UInt8) := [high b,low b]
private def put (s : String) (b : UInt8) := (s.push (high b)).push (low b)
private def add (s text : String) := text.toUTF8.data.foldl put (s.push '_')

def component (s : String) := s.toUTF8.data.toList.flatMap hex

private theorem writes (bs : List UInt8) (s : String) : (bs.foldl put s).toList = s.toList ++ bs.flatMap hex := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih]
    simp [put,hex,String.push]

private theorem add_eq (s text : String) : (add s text).toList = s.toList ++ '_' :: component text := by
  rw [add,←Array.foldl_toList,writes]
  simp [String.push,component]

theorem member_parts (pkg mod name : String) :
    (memberName pkg mod name).toList = "mixed_".toList ++ (component pkg ++ '_' :: (component mod ++ '_' :: component name)) := by
  have eq : memberName pkg mod name = add (add (add "mixed" pkg) mod) name := by
    simp [memberName,add,put,high,low,digit,Id.run]
    rfl
  rw [eq,add_eq,add_eq,add_eq]
  simp [List.append_assoc]

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (nonempty : ∀ x, (f x).length > 0) :
    xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_cons,List.length_append]
    have h := nonempty x
    omega

theorem member_length (pkg mod name : String) : name.length < (memberName pkg mod name).length := by
  have wide : name.toList.length ≤ name.toUTF8.data.toList.length :=
    flat_length name.toList String.utf8EncodeChar (by simp [String.length_utf8EncodeChar,Char.utf8Size_pos])
  have enc : name.toUTF8.data.toList.length ≤ (component name).length := flat_length _ hex (by simp [hex])
  change name.toList.length < (memberName pkg mod name).toList.length
  rw [member_parts]
  simp only [List.length_append,List.length_cons]
  omega

private theorem alphabet : ∀ i : Fin 16, digit i ∈ "0123456789abcdef".toList := by decide
private theorem digits_inj : ∀ i j : Fin 16, digit i = digit j → i = j := by decide

private theorem high_bound (b : UInt8) : b.toNat / 16 < 16 := by
  have h : b.toNat < 256 := b.toNat_lt_size
  omega

theorem encoded_digit {s : String} (h : c ∈ component s) : c ∈ "0123456789abcdef".toList := by
  obtain ⟨b,_,key⟩ := List.mem_flatMap.mp h
  simp only [hex,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl|rfl
  · exact alphabet ⟨_,high_bound b⟩
  · exact alphabet ⟨b.toNat % 16,by omega⟩

theorem separator (s : String) : '_' ∉ component s := fun h =>
  (by decide : '_' ∉ "0123456789abcdef".toList) (encoded_digit h)

private theorem byte (a b : UInt8) (h : high a = high b) (l : low a = low b) : a = b := by
  have upper := digits_inj ⟨_,high_bound a⟩ ⟨_,high_bound b⟩ h
  have lower := digits_inj ⟨a.toNat % 16,by omega⟩ ⟨b.toNat % 16,by omega⟩ l
  have high_eq : a.toNat / 16 = b.toNat / 16 := congrArg Fin.val upper
  have low_eq : a.toNat % 16 = b.toNat % 16 := congrArg Fin.val lower
  apply UInt8.toNat_inj.mp
  omega

private theorem bytes {xs ys : List UInt8} (eq : xs.flatMap hex = ys.flatMap hex) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases eq
  | cons a xs ih =>
    cases ys with
    | nil => cases eq
    | cons b ys =>
      simp only [List.flatMap_cons,hex,List.cons_append,List.nil_append,List.cons.injEq] at eq
      rw [byte _ _ eq.1 eq.2.1,ih eq.2.2]

theorem component_inj (h : component x = component y) : x = y := by
  have eq : x.toUTF8 = y.toUTF8 := congrArg ByteArray.mk (Array.toList_inj.mp (bytes h))
  simpa using congrArg String.fromUTF8? eq

private theorem peel (eq : component a ++ '_' :: xs = component b ++ '_' :: ys) : a = b ∧ xs = ys := by
  have index := congrArg (List.idxOf '_') eq
  simp [List.idxOf_append,separator] at index
  obtain ⟨same,rest⟩ := List.append_inj eq index
  exact ⟨component_inj same,(List.cons.inj rest).2⟩

theorem member_name_iff : memberName p m n = memberName p' m' n' ↔ p = p' ∧ m = m' ∧ n = n' := by
  constructor
  · intro same
    have eq := congrArg String.toList same
    rw [member_parts,member_parts] at eq
    obtain ⟨pkg,rest⟩ := peel (List.append_cancel_left eq)
    obtain ⟨mod,tail⟩ := peel rest
    exact ⟨pkg,mod,component_inj tail⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end ViveProofs.Effects.Package
