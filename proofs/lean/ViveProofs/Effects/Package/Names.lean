-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest
import ViveProofs.Text.UTF8
import ViveProofs.Text.Hex
import ViveProofs.Parser.Family.Grammar.Private
import ViveProofs.Wire.Component

/-! The physical package key is a sequence of UTF-8 strings. A byte
    contributes two hexadecimal digits, and each component starts
    after an underscore outside the digit alphabet. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package (physicalName memberName Inputs)

def component (s : String) := s.toUTF8.data.toList.flatMap Text.Hex.digits

def segments (parts : List String) : List Char := parts.flatMap (fun p => '_' :: component p)

private theorem fold_bytes (bs : ByteArray) (f : String → UInt8 → String) (s : String) :
    bs.foldl f s = bs.data.foldl f s := by
  have loop (n i : Nat) (a : String) :
      ByteArray.foldlM.loop (m := Id) f bs bs.size (Nat.le_refl _) n i a =
      Array.foldlM.loop (m := Id) f bs.data bs.size (Nat.le_refl _) n i a := by
    induction n generalizing i a with
    | zero => simp [ByteArray.foldlM.loop,Array.foldlM.loop]
    | succ n ih =>
      rw [ByteArray.foldlM.loop,Array.foldlM.loop]
      split
      · exact ih _ _
      · rfl
  simp only [ByteArray.foldl,Array.foldl,ByteArray.foldlM,Array.foldlM,Nat.le_refl,↓reduceDIte,Nat.sub_zero]
  exact loop _ _ s

private theorem materialized (parts : List String) (seed : String) :
    (parts.foldl (fun out part => part.toUTF8.foldl Vive.Core.ByteLiterals.appendHexByte (out.push '_')) seed).toList =
      seed.toList ++ segments parts := by
  induction parts generalizing seed with
  | nil => simp [segments]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,fold_bytes,Text.Hex.appended]
    simp [segments,component,Text.Hex.encode,String.push]

theorem physical_parts (parts : List String) : (physicalName parts).toList = "#`mixed".toList ++ segments parts :=
  materialized parts "#`mixed"

open Vive.Source.FileNames (modulePrefix)

theorem package_unspellable (parts : List String) : Parser.Family.Unspellable (physicalName parts) :=
  Parser.Family.unspellable (physical_parts parts)

theorem file_unspellable (file member : String) : Parser.Family.Unspellable (modulePrefix file ++ member) := by
  have shape : (modulePrefix file ++ member).toList =
      "#`module_".toList ++ (Vive.Identifier.component file ++ "_" ++ member).toList := by
    simp [modulePrefix,String.toList,String.data_append,List.append_assoc]
  exact Parser.Family.unspellable shape

theorem file_symbol_iff : modulePrefix file ++ a = modulePrefix other ++ b ↔ file = other ∧ a = b := by
  constructor
  · intro same
    have eq := congrArg String.toList same
    simp only [modulePrefix,String.toList,String.data_append,List.append_assoc] at eq
    obtain ⟨rfl,tail⟩ := Wire.Component.boundary (List.append_cancel_left eq)
    exact ⟨rfl,String.ext (List.append_cancel_left tail)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem file_symbol_apart (file n : String) (parts : List String) : modulePrefix file ++ n ≠ physicalName parts := by
  intro same
  have eq := congrArg String.toList same
  rw [physical_parts] at eq
  simp [modulePrefix,String.toList,String.data_append,List.append_assoc] at eq

theorem member_parts (pkg mod name : String) :
    (memberName pkg mod name).toList = "#`mixed_".toList ++ (component pkg ++ '_' :: (component mod ++ '_' :: component name)) := by
  rw [memberName,physical_parts]; simp [segments]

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
  have enc : name.toUTF8.data.toList.length ≤ (component name).length := flat_length _ Text.Hex.digits (by simp [Text.Hex.digits])
  change name.toList.length < (memberName pkg mod name).toList.length
  rw [member_parts]
  simp only [List.length_append,List.length_cons]
  omega

private theorem alphabet : ∀ i : Fin 16, i.val.digitChar ∈ "0123456789abcdef".toList := by decide

theorem encoded_digit {s : String} (h : c ∈ component s) : c ∈ "0123456789abcdef".toList := by
  obtain ⟨b,_,key⟩ := List.mem_flatMap.mp h
  simp only [Text.Hex.digits,List.mem_cons,List.not_mem_nil,or_false] at key
  have bound := b.toNat_lt
  rcases key with rfl|rfl
  · exact alphabet ⟨b.toNat / 16,by omega⟩
  · exact alphabet ⟨b.toNat % 16,by omega⟩

theorem separator (s : String) : '_' ∉ component s := fun h =>
  (by decide : '_' ∉ "0123456789abcdef".toList) (encoded_digit h)

theorem component_inj (h : component x = component y) : x = y := by
  have bytes : x.toUTF8.data.toList = y.toUTF8.data.toList := Text.Hex.injective (congrArg String.mk h)
  have eq : x.toUTF8 = y.toUTF8 := congrArg ByteArray.mk (Array.toList_inj.mp bytes)
  simpa using congrArg String.fromUTF8? eq

theorem segment_char (mem : c ∈ segments parts) : c = '_' ∨ c ∈ "0123456789abcdef".toList := by
  obtain ⟨_,_,char⟩ := List.mem_flatMap.mp mem
  exact (List.mem_cons.mp char).imp_right encoded_digit

private theorem next (part : String) (rest : List String) :
    (component part ++ segments rest).idxOf '_' = (component part).length := by
  cases rest <;> simp [List.idxOf_append,separator,segments,List.idxOf_eq_length]

private theorem decode {xs ys : List String} (same : segments xs = segments ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases same
  | cons a xs ih =>
    cases ys with
    | nil => cases same
    | cons b ys =>
      have eq : component a ++ segments xs = component b ++ segments ys := (List.cons.inj same).2
      have size := congrArg (List.idxOf '_') eq
      rw [next,next] at size
      obtain ⟨head,tail⟩ := List.append_inj eq size
      rw [component_inj head,ih tail]

theorem physical_name_iff : physicalName xs = physicalName ys ↔ xs = ys := by
  constructor
  · intro same
    have eq := congrArg String.toList same
    rw [physical_parts,physical_parts] at eq
    exact decode (List.append_cancel_left eq)
  · rintro rfl; rfl

theorem member_name_iff : memberName p m n = memberName p' m' n' ↔ p = p' ∧ m = m' ∧ n = n' := by
  simp [memberName,physical_name_iff]

theorem symbol_parts (i : Inputs) (path n : String) :
    (i.symbols path).get n = match i.memberOwner? path with
      | some m => memberName i.identity m n
      | none => physicalName [i.identity,"",path.drop i.directory.length,n] := by
  unfold Inputs.symbols
  cases i.memberOwner? path <;> rfl

theorem declared_symbol (i : Inputs) (owner : i.owners[path]? = some m) :
    (i.symbols path).get n = memberName i.identity m n := by
  simp [symbol_parts,Inputs.memberOwner?,owner]

theorem unit_symbol_iff (i j : Inputs) (p q : String)
    (left : i.owners[p]? = none) (right : j.owners[q]? = none)
    (ordinary : i.identity ≠ "std@1") (other : j.identity ≠ "std@1") :
    (i.symbols p).get n = (j.symbols q).get n' ↔
      i.identity = j.identity ∧ p.drop i.directory.length = q.drop j.directory.length ∧ n = n' := by
  simp [symbol_parts,Inputs.memberOwner?,left,right,ordinary,other,physical_name_iff]

theorem unit_symbol_apart (i : Inputs) (path : String) (owner : i.owners[path]? = none)
    (ordinary : i.identity ≠ "std@1") : (i.symbols path).get label ≠ memberName pkg mod name := by
  simp [symbol_parts,Inputs.memberOwner?,owner,ordinary,memberName,physical_name_iff]

end ViveProofs.Effects.Package
