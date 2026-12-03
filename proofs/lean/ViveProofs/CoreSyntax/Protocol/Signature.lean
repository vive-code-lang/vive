-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Capabilities
import ViveProofs.CoreSyntax.Protocol.Grants

/-! Markers in a physical header and its result lists. Filling
    a bare result's type leaves its protocol markers intact. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Signature Exit Field Formal)

def signs := matching "@"

def incoming (s : Signature) := signs (s.entry.map Field.entryToken)

def outgoing (s : Signature) (e : Exit) := signs (e.tokens s.entry)

theorem signs_only (ws : List String) : Only (signs ws) := fun _ mem => (List.mem_filter.mp mem).2

theorem marker {w : String} : w.startsWith "@" ↔ w.toList.head? = some '@' := by
  rw [Text.startsWith_iff,List.head?_eq_some_iff]; rfl

private theorem typed {w : String} (off : w.startsWith "@" = false) : (w ++ ":" ++ ty).startsWith "@" = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  have before : w.toList.head? ≠ some '@' := fun h => by rw [marker.mpr h] at off; cases off
  have starts := marker.mp present
  change w.data.head? ≠ some '@' at before
  simp only [String.toList,String.data_append] at starts
  cases ws : w.data with
  | nil => rw [ws] at starts; cases starts
  | cons => exact before (by simpa [ws] using starts)

private def fill (s : Signature) (w : String) :=
  if w.contains ':' || w.startsWith "@" || w.startsWith "%" then w
  else match s.formals.find? (·.name == w) with
    | some f => f.type.elim w (fun ty => w ++ ":" ++ ty)
    | none => w

private theorem filled {s : Signature} (ws : List String) : signs (ws.map (fill s)) = signs ws := by
  have stable (w : String) : (fill s w).startsWith "@" = w.startsWith "@" ∧ (w.startsWith "@" → fill s w = w) := by
    cases tag : w.startsWith "@"
    · simp only [Bool.false_eq_true,false_implies,and_true]
      unfold fill
      split
      · exact tag
      split
      · rename_i f _
        cases f.type
        · exact tag
        · exact typed tag
      · exact tag
    · simp [fill,tag]
  unfold signs matching
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases eq : w.startsWith "@"
    · simp [eq,(stable w).1,ih]
    · simp [(stable w).2 eq,eq,ih]

theorem exit_fields (s : Signature) (x : Exit) : signs (s.exitFields x) = outgoing s x := filled (x.tokens s.entry)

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

