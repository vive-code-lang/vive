-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Catalog
import ViveProofs.Text.Split

/-! Typed exit positions can ground a bare slot. The first position
    spelling the slot and a non-vacant type supplies that evidence,
    with the success exit preceding the error exit. -/
namespace ViveProofs.CoreSyntax.Layouts.Index
open Vive.Frontend.Layouts
open Vive.Source (Signature Formal Declaration Module)

def stem (s : String) := String.mk (s.toList.takeWhile (· != '<'))

theorem siteOf_eq : siteOf file s = (file,stem s) := by
  unfold siteOf stem
  rw [show (s.splitOn "<").head! = _ from Text.splitOn_head s '<']

def Split (word name ty : String) :=
  word.toList = name.toList ++ ':' :: ty.toList ∧ ':' ∉ name.toList ∧ ':' ∉ ty.toList

private def readType (name w : String) :=
  match w.splitOn ":" with
  | [n,ty] => if n == name && ty != "vacant" then some ty else none
  | _ => none

def Typed (name ty w : String) := Split w name ty ∧ ty ≠ "vacant"

private theorem readType_iff : readType name w = some ty ↔ Typed name ty w := by
  constructor
  · intro hit
    unfold readType at hit
    split at hit
    · rename_i n t eq
      split at hit
      · rename_i ok
        cases Option.some.inj hit
        obtain ⟨rfl,ne⟩ := show n = name ∧ ty ≠ "vacant" by simpa using ok
        exact ⟨(Text.splitOn_two w ':').mp eq,ne⟩
      · cases hit
    · cases hit
  · rintro ⟨form,ne⟩
    have eq : w.splitOn ":" = [name,ty] := (Text.splitOn_two w ':').mpr form
    simp [readType,eq,ne]

def Result (sig : Signature) (name ty : String) :=
  ∃ pre tok post, sig.ok.fields ++ sig.err.fields = pre ++ tok :: post ∧
    Typed name ty tok ∧ ∀ t ∈ pre, ∀ u, ¬Typed name u t

theorem result_iff : (sig : Signature).resultType name = some ty ↔ Result sig name ty := by
  change (sig.ok.fields ++ sig.err.fields).findSome? (readType name) = _ ↔ _
  have none_ (w) : readType name w = none ↔ ∀ u, ¬Typed name u w := by
    simp only [←readType_iff]
    cases readType name w <;> simp
  simp only [List.findSome?_eq_some_iff,Result,readType_iff,none_]

def Evidence (sig : Signature) (f : Formal) (ty : String) := f.type = some ty ∨ f.type = none ∧ Result sig f.name ty

private theorem evidence_iff : formalType? site sig.declaredType f = some (key,ty) ↔ key = (site,f.name) ∧ Evidence sig f ty := by
  cases t : f.type <;> cases r : sig.resultType f.name <;>
    simp [formalType?,Signature.declaredType,Evidence,← result_iff,t,r,eq_comm]

def Annotated (ms : List Module) (key : SlotId) (ty : String) :=
  ∃ m ∈ ms, ∃ d ∈ m.declarations.toList, ∃ p f, d.procedure = some p ∧
    Vive.Source.Field.slot f ∈ p.frame.entry ∧ key = ((m.file.getD "",stem p.name),f.name) ∧ Evidence p.frame f ty

theorem formal_iff : f ∈ (sig : Signature).formals ↔ Vive.Source.Field.slot f ∈ sig.entry := by
  rw [Signature.formals,List.mem_filterMap]
  constructor
  · rintro ⟨field,member,hit⟩
    cases field <;> cases hit
    exact member
  · intro member
    exact ⟨.slot f,member,rfl⟩

private theorem declared : (key,ty) ∈ annotations file d ↔ ∃ p f, d.procedure = some p ∧
    Vive.Source.Field.slot f ∈ p.frame.entry ∧ key = ((file,stem p.name),f.name) ∧ Evidence p.frame f ty := by
  cases p : d.procedure <;>
    simp [annotations,definition,p,List.mem_filterMap,formal_iff,siteOf_eq,evidence_iff]

theorem annotations_iff : (key,ty) ∈ bindings ms annotations ↔ Annotated ms key ty := by
  simp only [contributed,declared,Annotated]

theorem signatures_grounded (hit : (catalog ms).signatures[key]? = some ty) : Annotated ms key ty := by
  rw [signatures] at hit
  exact annotations_iff.mp (latest_mem hit)

theorem signatures_available (source : Annotated ms key ty) : ∃ u, (catalog ms).signatures[key]? = some u := by
  have m := annotations_iff.mpr source
  rw [signatures,← Option.isSome_iff_exists,latest,List.lookup_isSome_iff]
  exact ⟨_,List.mem_reverse.mpr m,by simp⟩

end ViveProofs.CoreSyntax.Layouts.Index

