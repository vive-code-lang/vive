-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Frontend.Capabilities
import ViveProofs.CoreSyntax.Protocol.Grants
import ViveProofs.Text.Split

/-! Markers in a physical header and its result lists. Filling
    a bare result's type leaves its protocol markers intact. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Signature Exit Field Formal splitFields)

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

private def fill (s : Signature) (w : String) :=
  if w.contains ':' || w.startsWith "@" || w.startsWith "%" then w
  else match s.formals.find? (·.name == w) with
    | some f => f.type.elim w (fun ty => w ++ ":" ++ ty)
    | none => w

private theorem filled {s : Signature} (ws : List String) : signs (ws.map (fill s)) = signs ws := by
  have stable : Stable (fill s) := by
    intro w
    cases tag : w.startsWith "@"
    · simp only [Bool.false_eq_true,false_implies,and_true]
      unfold fill
      split
      · exact tag
      split
      · rename_i f _
        cases f.type
        · exact tag
        · exact (leading w _).trans tag
      · exact tag
    · simp [fill,tag]
  exact stable.map ws

theorem exit_fields (s : Signature) (x : Exit) : signs (s.exitFields x) = outgoing s x := filled (x.tokens s.entry)

private def fieldName (w : String) := (splitFields w ':').head!

private theorem fieldName_typed (name ty : String) : fieldName (name ++ ":" ++ ty) = fieldName name := by
  change ((name ++ ":" ++ ty).splitOn (String.singleton ':')).head! = (name.splitOn (String.singleton ':')).head!
  rw [Text.splitOn_head,Text.splitOn_head]
  apply congrArg String.mk
  simp only [String.toList,String.data_append,List.append_assoc]
  change ((name.data ++ ':' :: ty.data).takeWhile (· != ':')) = name.data.takeWhile (· != ':')
  induction name.data with
  | nil => simp
  | cons c cs ih => by_cases same : c = ':' <;> simp [same,ih]

/-- Adding type annotations to bare exit names preserves every return destination. -/
theorem exit_names (s : Signature) (e : Exit) :
    (s.exitFields e).map (fun w => (splitFields w ':').head!) =
      (e.tokens s.entry).map (fun w => (splitFields w ':').head!) := by
  change (s.exitFields e).map fieldName = (e.tokens s.entry).map fieldName
  simp only [Signature.exitFields,List.map_map]
  apply List.map_congr_left
  intro w _
  dsimp only [Function.comp_apply]
  split
  · rfl
  split
  · rename_i f _
    cases f.type
    · rfl
    · exact fieldName_typed w _
  · rfl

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
