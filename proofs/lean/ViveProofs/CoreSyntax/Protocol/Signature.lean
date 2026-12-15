-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Fields
import Vive.Source.Signature.ResultTypes
import Vive.Frontend.Capabilities
import ViveProofs.CoreSyntax.Protocol.Grants
import ViveProofs.Text.Split

/-! Markers in a physical header and its result lists. Completing
    a result's type or origin preserves its name and protocol markers. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Signature Exit Field splitFields)

def signs := matching "@"

def incoming (s : Signature) := signs (s.entry.map Field.entryToken)

def outgoing (s : Signature) (e : Exit) := signs (e.tokens s.entry)

theorem signs_only (ws : List String) : Only (signs ws) := fun _ mem => (List.mem_filter.mp mem).2

theorem marker {w : String} : w.startsWith "@" ↔ w.toList.head? = some '@' := by
  rw [Text.startsWith_iff,List.head?_eq_some_iff]; rfl

theorem leading (n ty : String) : (n ++ ":" ++ ty).startsWith "@" = n.startsWith "@" := by
  apply Bool.eq_iff_iff.mpr
  rw [marker,marker]
  simp only [String.toList,String.data_append]
  cases n.data <;> simp

def Stable (f : String → String) := ∀ w, (f w).startsWith "@" = w.startsWith "@" ∧ (w.startsWith "@" → f w = w)

theorem Stable.map (stable : Stable f) (ws : List String) : signs (ws.map f) = signs ws := by
  unfold signs matching
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases eq : w.startsWith "@"
    · simp [eq,(stable w).1,ih]
    · simp [(stable w).2 eq,eq,ih]

open Vive.Source.Signature (liveSlot? exitField exitFields)

private def fieldName (w : String) := (splitFields w ':').head!

private theorem fieldName_data (w : String) : (fieldName w).data = w.data.takeWhile (· != ':') :=
  congrArg String.data (Text.splitOn_head w ':')

private theorem fieldName_marker (w : String) : (fieldName w).startsWith "@" = w.startsWith "@" := by
  apply Bool.eq_iff_iff.mpr
  rw [marker,marker]
  simp only [String.toList,fieldName_data]
  cases w.data with
  | nil => simp
  | cons a tail => by_cases sep : a = ':' <;> simp [sep]

private theorem fieldName_typed (w ty : String) : fieldName (fieldName w ++ ":" ++ ty) = fieldName w := by
  apply String.ext
  simp only [fieldName_data,String.data_append,List.append_assoc]
  induction w.data with
  | nil => simp
  | cons c cs ih => by_cases sep : c = ':' <;> simp_all

variable {lookup : String → Option String → Option String}

private theorem preservedName (w : String) : fieldName (exitField lookup w) = fieldName w := by
  simp only [exitField]
  split
  · rfl
  split
  · rfl
  rename_i name written pick
  have eq : fieldName w = name := by
    simp only [liveSlot?] at pick
    split at pick <;> try contradiction
    rw [Header.slotField] at pick
    unfold fieldName
    generalize splitFields w ':' = parts at *
    cases parts <;> simp_all [List.head!]
  subst name
  split
  · rfl
  cases lookup (fieldName w) written
  · rfl
  · exact fieldName_typed w _

private theorem stable : Stable (exitField lookup) := by
  intro w
  refine ⟨?_,fun tag => ?_⟩
  · rw [← fieldName_marker,preservedName,fieldName_marker]
  · have mark : Vive.Source.hasMarker w '@' = true := tag
    simp [exitField,liveSlot?,mark]

theorem exit_fields (s : Signature) (x : Exit) : signs (exitFields s x lookup) = outgoing s x := by
  unfold exitFields
  split
  · rfl
  simp only [outgoing,Exit.tokens,signs,matching,List.filter_append]
  exact congrArg (List.append _) (stable.map x.fields)

theorem exit_names (s : Signature) (e : Exit) :
    (exitFields s e lookup).map (fun w => (splitFields w ':').head!) =
      (e.tokens s.entry).map (fun w => (splitFields w ':').head!) := by
  change (exitFields s e lookup).map fieldName = (e.tokens s.entry).map fieldName
  have plain : fieldName ∘ exitField lookup = fieldName := funext preservedName
  unfold exitFields
  split
  · rfl
  simp [Exit.tokens,List.map_append,List.map_map,plain]

def identities (fields : List Field) := fields.filterMap fun
  | .capability w => some w
  | _ => none

def Lexical (s : Signature) := ∀ f ∈ s.entry, f.entryToken.startsWith "@" ↔ ∃ w, f = Field.capability w

theorem input_identities (well : Lexical s) : incoming s = identities s.entry := by
  unfold incoming signs matching identities
  unfold Lexical at well
  generalize s.entry = xs at well ⊢
  induction xs with
  | nil => rfl
  | cons f tail ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp well
    have more := ih rest
    cases f <;> simp at yes <;> simp [yes,more]
    rfl

theorem inherited (well : Lexical s) : outgoing s e =
    (if e.inheritEntry then incoming s else []) ++ signs e.fields := by
  unfold outgoing Exit.tokens
  cases e.inheritEntry <;> simp only [Bool.false_eq_true,if_false,if_true,List.nil_append]
  unfold signs matching incoming
  rw [List.filter_append]
  congr 1
  unfold signs matching
  unfold Lexical at well
  generalize s.entry = xs at well ⊢
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp well
    have more := ih rest
    cases f with
    | group | capability => simp [List.filter_cons,more]
    | slot f => cases live : f.live <;> simp at yes <;> simp [yes,live,more]

end ViveProofs.CoreSyntax.Protocol
