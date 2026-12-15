-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Static
import ViveProofs.Parser.Family.Lines.Projection.Prefix
import ViveProofs.CodeColumns.Values
import Vive.Core.Result.Lists

/-! A named code table binds its member and any declared fields.
    Byte fields keep their input token, and numeric fields render
    the resolved bits or ordinal as digits. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source (Line)
namespace Projection
open Vive.Core.Result (bind_ok)
open Vive.Surface.Frame (CodeGroup)
open Vive.Surface.Frame.CodeColumns (bindings Column cell)
open CodeColumns (Meaning escapeDigit)

private theorem raw (h : Items d) (j : Nat) : Written d.body[j+1]!.words := by
  by_cases ok : j+1 < d.body.size
  · rw [getElem!_pos d.body (j+1) ok]
    have hit : (d.body.toList.drop 1)[j]? = some d.body[j+1] := by simp [Nat.add_comm,ok]
    exact h _ (List.mem_of_getElem? hit)
  · rw [getElem!_neg d.body (j+1) ok]
    change Written []
    simp [Written]

private theorem operand (ok : Single v) (c : Column)
    (hit : (match c.encoding with | .bytes => pure v | _ => cell codes at_ c v) = .ok result) : Single result := by
  cases c with
  | mk n field k =>
    cases k with
    | bytes => cases hit; exact ok
    | unsigned w =>
      obtain ⟨_,_,_,rfl⟩ := (CodeColumns.cell_iff codes ⟨n,field,.unsigned w⟩).mp hit
      exact number _
    | floating p =>
      obtain ⟨_,rfl⟩ := (CodeColumns.cell_iff codes ⟨n,field,.floating p⟩).mp hit
      exact number _

theorem encoded (bytes : List UInt8) : Single (Text.Hex.encode bytes) := by
  intro hit
  obtain ⟨n,ok⟩ := Text.Hex.encoded_digit hit
  have bad : Vive.Core.ByteLiterals.hex '\n' = none := by decide
  rw [bad] at ok
  contradiction

private theorem push_char (ok : Single s) (h : c ≠ '\n') : Single (s.push c) :=
  List.not_mem_append ok (by simp [Ne.symm h])

private theorem escaped_line (src : '\n' ∉ xs) (init : Single x.1) :
    Single (List.foldl escapeDigit x xs).1 := by
  induction xs generalizing x with
  | nil => exact init
  | cons c cs ih =>
    simp only [List.mem_cons,not_or] at src
    apply ih src.2
    apply push_char _ (Ne.symm src.1)
    change Single (if x.2 then x.1 ++ "\\x" else x.1)
    split
    · exact init.append (by decide)
    · exact init

theorem token_line (h : Single hex) : Single (Vive.Surface.Frame.CodeColumns.byteToken hex) := by
  rw [CodeColumns.token_fold]
  exact push_char (escaped_line h (by decide)) (by decide)

private theorem tuple (h : Vive.Surface.Frame.CodeColumns.bindings codes g n = .ok rows) (ok : Book g) : ∀ vs ∈ rows.toList, Written vs.toList := by
  unfold Vive.Surface.Frame.CodeColumns.bindings at h
  split at h
  rotate_left
  · split at h <;> try contradiction
    simp only [bind,pure,Except.bind,Except.pure,Except.ok.injEq] at h
    subst rows
    rw [Array.toList_map]
    intro vs mem
    obtain ⟨⟨key,i⟩,at_,rfl⟩ := List.mem_map.mp mem
    exact List.forall_mem_cons.mpr ⟨ok.names _ at_,by simpa using number i⟩
  rename_i a hit
  obtain ⟨src,names,pending,rfl,clean⟩ := ok.cells a hit
  obtain ⟨d,qual,h⟩ := bind_ok h
  have items : Items d := by
    cases pending
    · cases Except.ok.inj qual
      exact fun _ hit => clean _ (List.mem_of_mem_drop hit)
    · exact qualify_items clean qual
  obtain ⟨fields,_,h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  simp only [pure_bind] at h
  intro vs mem
  obtain ⟨i,idx⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
  obtain ⟨⟨name,_⟩,hit,entry⟩ := Vive.Core.Result.mapIdxM_source h idx
  have first := ok.names _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))
  have data := raw items i
  dsimp only at entry
  split at entry <;> try contradiction
  obtain ⟨rest,vs,same⟩ := (CodeColumns.readCells_iff ..).mp entry
  rw [same]
  refine List.forall_mem_cons.mpr ⟨first,?_⟩
  intro v hit
  obtain ⟨j,idx⟩ := List.getElem?_of_mem hit
  obtain ⟨⟨⟨field,_⟩,x⟩,value,got⟩ := Vive.Core.Result.mapM_source vs idx
  have valid := data x (List.mem_of_mem_tail (List.of_mem_zip (List.mem_of_getElem? value)).2)
  cases field with
  | mk name_ field enc =>
    cases enc with
    | bytes =>
      dsimp only at got
      split at got
      · obtain ⟨payload,read,issued⟩ := bind_ok got
        cases issued
        obtain ⟨bytes,_,rfl⟩ := (CodeColumns.cell_iff codes ⟨name_,field,.bytes⟩).mp read
        exact token_line (encoded bytes)
      · cases got; exact valid
    | unsigned w => exact operand valid ⟨name_,field,.unsigned w⟩ got
    | floating p => exact operand valid ⟨name_,field,.floating p⟩ got

theorem fields (read : Vive.Surface.Frame.Family.declaredFields? codes site key = some fs) (indexed : Bool) :
    ∀ vs ∈ (Vive.Surface.Frame.Family.fieldRows fs indexed).toList, Written vs.toList := by
  unfold Vive.Surface.Frame.Family.declaredFields? at read
  have valid := List.all_eq_true.mp (Option.filter_eq_some.mp read).2
  intro vs mem
  obtain ⟨i,idx⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
  rw [fieldRow_at] at idx
  obtain ⟨⟨k,t⟩,hit,rfl⟩ := Option.map_eq_some.mp idx
  have single := name ((Grammar.Lexical.name_iff _ true).mp (valid _ (List.mem_of_getElem? hit)))
  cases indexed <;> simp [Written,single,number i]

private theorem contents (bound : Contents (({codes,bindings?} : Vive.Surface.Frame.Family.Scope).atSite site) key pair n product rows)
    (books : Books codes) :
    ∀ vs ∈ rows.toList, Written vs.toList := by
  unfold Contents at bound
  split at bound
  · obtain ⟨_,hit,_,rfl⟩ := bound
    unfold Vive.Surface.Frame.Family.Scope.fields? at hit
    split at hit
    · exact fields hit _
    · simp [Vive.Surface.Frame.Family.Scope.atSite] at hit
  obtain lit | ⟨_,g,found,read⟩ := bound
  · exact fun _ v => (lit.checked v).2
  have ok := (books.atSite site).1 _ g found
  split at read
  · exact tuple read ok
  rw [read,Array.toList_map]
  intro v mem
  obtain ⟨⟨name,_⟩,hit,rfl⟩ := List.mem_map.mp mem
  simpa [Written] using ok.names _ hit

theorem byName (h : ByName { codes, bindings? } pair n s rows t) (books : Books codes) :
    ∀ vs ∈ rows.toList, Written vs.toList := by
  obtain ⟨_,_,_,_,_,_,bound⟩ := h
  exact contents bound books

end Projection

end Lines

end ViveProofs.Parser.Family
