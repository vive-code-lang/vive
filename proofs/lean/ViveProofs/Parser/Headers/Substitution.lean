-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.InputGroups
import ViveProofs.Parser.Headers.Procedure
import ViveProofs.Parser.Headers.Arithmetic
import ViveProofs.Except

/-! Replacing a named signature preserves its exits and the body's
    source sites. Qualification changes only the declared name. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame
open Vive.Surface.Frame.Logical (Signatures SignatureTemplate signatureFor? signatureAt namedPrefix namedBody expandNamed substitute nameIndex argumentStart)
open Direct (word word_test)

theorem namedBody_at : (namedBody ts)[j]? = ts[j]?.map
    (fun t => if j = 0 ∧ t.text = "=>" then { t with text := "<body>" } else t) := by
  by_cases first : j = 0
  · subst j; simp [namedBody,Array.getElem?_modify]
  · simp [namedBody,Array.getElem?_modify,first,Ne.symm first]

theorem namedBody_site {j : Nat} : ((namedBody ts)[j]?).map (·.toSite) = (ts[j]?).map (·.toSite) := by
  rw [namedBody_at]
  cases ts[j]? with
  | none => rfl
  | some t => by_cases h : j = 0 ∧ t.text = "=>" <;> simp [h]

def Replaced (table : Signatures) (defaults : Vive.Surface.Frame.PlaceTypes) (tokens : Array Token)
    (i : Nat) (out : Array Token) (selected : Option (SignatureTemplate × Nat)) :=
  if tokens[i]?.any (fun t => t.lexical && t.text == ":") then
    ∃ sig, signatureFor? table defaults (signatureAt tokens (i+1)).1 = some sig ∧
      ¬(word tokens (nameIndex tokens+1) = some "<" ∧ word sig.tokens 0 = some "<") ∧
      let tail := namedBody (tokens.extract (i+2+(signatureAt tokens (i+1)).2) tokens.size)
      out = namedPrefix tokens i sig.tokens ++ tail ∧ selected = some (sig,tail.size)
  else out = tokens ∧ selected = none

theorem replaced_iff : expandNamed path table defaults tokens i = .ok (out,selected) ↔
    Replaced table defaults tokens i out selected := by
  unfold expandNamed Replaced
  simp only [Bool.and_eq_true,word_test]
  by_cases mark : tokens[i]?.any (fun t => t.lexical && t.text == ":")
  · cases eq : signatureFor? table defaults (signatureAt tokens (i+1)).1 <;>
      simp [mark,Vive.Surface.Frame.Logical.selectSignature,eq,pure,Except.pure,bind,Except.bind,Vive.Surface.failAt]
    split
    · rename_i both
      simp [both.1,both.2]
    · clear mark; simp_all [eq_comm]
  · simp [mark,pure,Except.pure,eq_comm]

/-- The selected declaration supplies the named prefix. The trailing
    count covers exactly the caller's remaining tokens. -/
theorem Replaced.selection (h : Replaced table defaults ts i out (some (sig,trailing))) :
    let tail := namedBody (ts.extract (i+2+(signatureAt ts (i+1)).2) ts.size)
    signatureFor? table defaults (signatureAt ts (i+1)).1 = some sig ∧
    out = namedPrefix ts i sig.tokens ++ tail ∧ trailing = tail.size := by
  unfold Replaced at h
  split at h
  · obtain ⟨_,found,_,body,same⟩ := h
    obtain ⟨rfl,count⟩ := Prod.mk.inj (Option.some.inj same)
    exact ⟨found,body,count⟩
  · cases h.2

open Vive.Surface.Frame.Logical (namespaceStem)

theorem namespace_stem (t : Token) (ok : Vive.Identifier.valid t.unquoted.text true) :
    namespaceStem t = t.unquoted.text := by
  unfold namespaceStem
  split
  · simp [ok]
  · rename_i h
    simp [Token.unquoted,h]

def qualifyAt (tokens : Array Token) (index : Nat) (qualifier : String) (j : Nat) :=
  if !qualifier.isEmpty && index+1 < tokens.size && index == j then
    tokens[j]?.map (fun n => {n with text := qualifier ++ namespaceStem n})
  else tokens[j]?

theorem qualify_at : (Logical.qualify tokens i q)[j]? = qualifyAt tokens i q j := by
  unfold Logical.qualify qualifyAt
  by_cases eq : i = j
  · subst j
    by_cases yes : (!q.isEmpty && i+1 < tokens.size) = true <;> simp [yes,Array.getElem?_modify]
  · by_cases yes : (!q.isEmpty && i+1 < tokens.size) = true <;> simp [yes,eq,Array.getElem?_modify]

theorem qualify_size : (Logical.qualify tokens i q).size = tokens.size := by unfold Logical.qualify; split <;> simp

theorem qualify_site {j : Nat} : ((Logical.qualify tokens i q)[j]?).map (·.toSite) = (tokens[j]?).map (·.toSite) := by
  rw [qualify_at]
  unfold qualifyAt
  split
  · cases tokens[j]? <;> rfl
  · rfl

theorem qualify_last : (Logical.qualify tokens i q).back? = tokens.back? := by
  simp only [Array.back?_eq_getElem?,qualify_size,qualify_at]
  unfold qualifyAt
  split
  · rename_i active
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at active
    omega
  · rfl

def Qualified (ts : Array Token) (i : Nat) (q : String) (out : Array Token) :=
  ∀ j : Nat, out[j]? = qualifyAt ts i q j

theorem qualified_iff : Logical.qualify ts i q = out ↔ Qualified ts i q out := by
  constructor
  · rintro rfl j; exact qualify_at
  · intro h
    apply Array.ext_getElem?
    intro j
    exact qualify_at.trans (h j).symm

def Substituted (ts : Array Token) (table : Signatures) (defaults : Vive.Surface.Frame.PlaceTypes)
    (q : String) (out : Array Token) (selected : Option (SignatureTemplate × Nat)) :=
  ∃ raw, Grouped table defaults ts raw ∧ ∃ expanded,
    Replaced table defaults raw (argumentStart ts) expanded selected ∧ Qualified expanded (nameIndex ts) q out

theorem substituted_iff : substitute path ts table defaults q = .ok (out,selected) ↔
    Substituted ts table defaults q out selected := by
  simp only [substitute,except_bind_ok_iff,Prod.exists,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,
    replaced_iff,grouped_iff,qualified_iff,Substituted,←and_assoc,exists_eq_right]

end ViveProofs.Parser.Headers
