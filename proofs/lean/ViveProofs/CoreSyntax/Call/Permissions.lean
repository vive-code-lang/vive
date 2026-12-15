-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ResourceEffect
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.CoreSyntax.Argument
import ViveProofs.Text.Join

/-! A call permit identifies an effect and a path rooted at one
    caller operand. Decimal roots denote indices. A symbolic root
    resolves to the first matching operand in argument order. -/
namespace ViveProofs.CoreSyntax.Call.Permissions
open Vive.Core.Effects (Permit parsePermit)
open Text (Delimited Natural)

abbrev Segment (w : String) := Grammar.Lexical.Name w false

def Root (names : List String) (text : String) (i : Nat) :=
  Natural text i ∨ ((¬∃ n, Natural text n) ∧ Index names text i)

theorem root_iff : (text.toNat? <|> names.findIdx? (· == text)) = some i ↔ Root names text i := by
  unfold Root
  simp only [←Text.toNat_iff,Index]
  cases text.toNat? <;> simp [List.findIdx?_eq_some_iff_getElem,beq_iff_eq]

def Spells (text effect key : String) (fields : List String) :=
  ∃ path labels, Delimited '@' text.toList [effect,path] ∧ Delimited '.' effect.toList labels ∧
    Delimited '.' path.toList (key::fields) ∧ (∀ n ∈ labels, Segment n) ∧ ∀ n ∈ fields, Segment n

theorem Spells.unique (a : Spells text effect key fields) (b : Spells text effect' key' fields') :
    effect = effect' ∧ key = key' ∧ fields = fields' := by
  obtain ⟨_,_,left,_,src,_⟩ := a
  obtain ⟨_,_,right,_,dst,_⟩ := b
  have eq := ((Text.splitOn_iff text '@').mpr left).symm.trans ((Text.splitOn_iff text '@').mpr right)
  obtain ⟨e,paths⟩ := List.cons.inj eq
  rw [(List.cons.inj paths).1] at src
  exact ⟨e,List.cons.inj (((Text.splitOn_iff _ '.').mpr src).symm.trans ((Text.splitOn_iff _ '.').mpr dst))⟩

def Member (names : List String) (text : String) (p : Permit) :=
  ∃ key, Spells text p.effect key p.fields ∧ Root names key p.slot

private theorem labels_iff : (xs : List String).all (Vive.Identifier.valid ·) ↔ ∀ n ∈ xs, Segment n := by
  simp only [List.all_eq_true,Grammar.Lexical.name_iff]

theorem permit_iff : parsePermit names text = .ok p ↔ Member names text p := by
  constructor
  · intro ok
    unfold parsePermit at ok
    split at ok <;> try contradiction
    rename_i label path effect
    split at ok <;> try contradiction
    rename_i key fields parts
    split at ok <;> try contradiction
    rename_i i index
    split at ok <;> try contradiction
    rename_i valid
    cases ok
    obtain ⟨l,f⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨labels,names_,effects⟩ := (Grammar.Lexical.namePath_iff _).mp l
    exact ⟨key,⟨path,labels,(Text.splitOn_iff _ '@').mp effect,names_,
      (Text.splitOn_iff _ '.').mp parts,effects,labels_iff.mp f⟩,root_iff.mp index⟩
  · rintro ⟨key,⟨path,labels,form,names_,members,effects,fields⟩,origin⟩
    have split_ : text.splitOn "@" = [p.effect,path] := (Text.splitOn_iff _ '@').mpr form
    have paths : path.splitOn "." = key :: p.fields := (Text.splitOn_iff _ '.').mpr members
    have tags := (Grammar.Lexical.namePath_iff p.effect).mpr ⟨labels,names_,effects⟩
    have root := root_iff.mpr origin
    simp [parsePermit,split_,paths,tags,root,labels_iff.mpr fields,pure,Except.pure,bind,Except.bind]

theorem Spells.resolve (s : Spells text effect key fields) :
    parsePermit names text = .ok p ↔ p.effect = effect ∧ p.fields = fields ∧ Root names key p.slot := by
  rw [permit_iff]
  constructor
  · rintro ⟨k,h,index⟩
    obtain ⟨a,rfl,b⟩ := h.unique s
    exact ⟨a,b,index⟩
  · rintro ⟨rfl,rfl,index⟩
    exact ⟨_,s,index⟩

end ViveProofs.CoreSyntax.Call.Permissions
