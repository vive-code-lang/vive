-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Static
import ViveProofs.Parser.Family.Lines.Projection.Prefix
import ViveProofs.CodeColumns.Values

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
open CodeColumns (Meaning)

private theorem mapped {xs : Array α} {f : α → Except String β} {i : Nat} (ok : xs.mapM f = .ok ys)
    (hit : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  have paired := CoreSyntax.Layouts.Matches.array (rule:=fun x y => f x = .ok y) (fun _ _ h => h) ok
  simpa using paired.index (i:=i) (b:=y) (by simpa using hit)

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
  | mk n k =>
    cases k with
    | bytes => cases hit; exact ok
    | unsigned w =>
      obtain ⟨_,_,_,rfl⟩ := (CodeColumns.cell_iff codes ⟨n,.unsigned w⟩).mp hit
      exact number _
    | floating p =>
      obtain ⟨_,rfl⟩ := (CodeColumns.cell_iff codes ⟨n,.floating p⟩).mp hit
      exact number _

theorem encoded (bytes : List UInt8) : Single (Text.Hex.encode bytes) := by
  intro hit
  obtain ⟨n,ok⟩ := Text.Hex.encoded_digit hit
  have bad : Vive.Core.ByteLiterals.hex '\n' = none := by decide
  rw [bad] at ok
  contradiction

private theorem push_char (ok : Single s) (h : c ≠ '\n') : Single (s.push c) :=
  List.not_mem_append ok (by simp [Ne.symm h])

private def escaped (x : String × Bool) (c : Char) : String × Bool :=
  ((if x.2 then x.1 ++ "\\x" else x.1).push c, !x.2)

private theorem escaped_line (src : '\n' ∉ xs) (init : Single x.1) :
    Single (List.foldl escaped x xs).1 := by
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
  have same : String.foldl escaped ("\"",true) hex = hex.toList.foldl escaped ("\"",true) :=
    Text.Suffix.foldl (i := 0) (Text.Suffix.start hex) _ _
  change Single ((hex.foldl escaped ("\"",true)).1.push '"')
  rw [same]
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
  obtain ⟨src,names,rfl,clean⟩ := ok.cells a hit
  obtain ⟨_,qual,h⟩ := bind_ok h
  obtain ⟨fields,_,h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  simp only [pure_bind] at h
  intro vs mem
  obtain ⟨i,idx⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
  obtain ⟨⟨⟨name,_⟩,j⟩,k,entry⟩ := mapped h idx
  rw [Array.getElem?_zipIdx] at k
  obtain ⟨pair,hit,eq⟩ := Option.map_eq_some.mp k
  cases eq
  have first := ok.names _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))
  have data := raw (qualify_items clean qual) i
  dsimp only at entry
  split at entry <;> try contradiction
  obtain ⟨rest,vs,entry⟩ := bind_ok entry
  cases entry
  rw [Array.toList_append]
  refine List.forall_mem_cons.mpr ⟨first,?_⟩
  intro v hit
  obtain ⟨j,idx⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hit)
  obtain ⟨⟨field,x⟩,pair,got⟩ := mapped vs idx
  rw [←Array.getElem?_toList,Array.toList_zip] at pair
  have value := (List.getElem?_zip_eq_some.mp pair).2
  simp only [Nat.zero_add] at value
  have valid := data x (List.mem_of_mem_tail (List.mem_of_getElem? value))
  cases field with
  | mk name_ enc =>
    cases enc with
    | bytes =>
      dsimp only at got
      split at got
      · obtain ⟨payload,read,issued⟩ := bind_ok got
        cases issued
        obtain ⟨bytes,_,rfl⟩ := (CodeColumns.cell_iff codes ⟨name_,.bytes⟩).mp read
        exact token_line (encoded bytes)
      · cases got; exact valid
    | unsigned w => exact operand valid ⟨name_,.unsigned w⟩ got
    | floating p => exact operand valid ⟨name_,.floating p⟩ got

private theorem contextual (scope : Vive.Surface.Frame.Family.Scope) (plain : scope.sites = #[])
    (bounds : Environment scope.rowBindings.get)
    (clean : ∀ vs ∈ rows.toList, Written vs.toList) :
    ∀ vs ∈ (scope.contextualRows key rows).toList, Written vs.toList := by
  unfold Vive.Surface.Frame.Family.Scope.contextualRows
  dsimp only
  simp only [plain,Array.getElem?_empty,Option.filter,Option.elim]
  split
  · split
    · exact clean
    rw [Array.toList_map]
    intro vs mem
    obtain ⟨raw,from_,rfl⟩ := List.mem_map.mp mem
    rw [Array.toList_map]
    intro x hx
    obtain ⟨v,has,rfl⟩ := List.mem_map.mp hx
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hit : scope.rowBindings.get[v]? with
    | none => exact clean raw from_ v has
    | some x => exact bounds _ _ hit
  · exact clean

theorem byName (h : ByName { codes, collection, rowBindings := .pure env } pair n s rows t)
    (books : Books codes) (positive : 0 < n) (bounds : Environment env) :
    ∀ vs ∈ rows.toList, Written vs.toList := by
  obtain ⟨_,_,_,raw,bound,rfl⟩ := h
  refine contextual _ ?_ ?_ ?_
  · rfl
  · exact bounds
  dsimp only [ResolvedRows] at bound
  split at bound
  · obtain ⟨ts,_,scan,lit,_⟩ := bound
    exact literal lit positive (stream (scanned_iff.mp scan))
  obtain ⟨_,⟨g,found,read⟩ | ⟨_,_,_,absurd,_⟩⟩ | lit := bound
  case inr => exact fun _ v => (lit.checked v).2
  rotate_left
  · cases absurd
  have ok := books _ g found
  split at read
  · exact tuple read ok
  rw [read,Array.toList_map]
  intro v mem
  obtain ⟨⟨name,_⟩,hit,rfl⟩ := List.mem_map.mp mem
  simpa [Written] using ok.names _ hit

end Projection

end Lines

end ViveProofs.Parser.Family
