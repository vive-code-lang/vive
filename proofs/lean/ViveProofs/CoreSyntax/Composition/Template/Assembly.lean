-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.Parser.Family.Assembly.Rebind

/-! An assembly declaration family binds the interpolation names.
    The body can start with either header and contain fragment calls.
    An explicit frame without calls derives the full Core production. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Parser.Family.Assembly (Symbolic)
open Parser.Family.Declared (Document Signature header_iff)
open Vive.Surface.Frame.DeclarationFamily (header readLine)
namespace NamedAssembly

def Content (block : String → List String → Prop) : List String → Prop
  | [] => False
  | hd::xs => block hd xs

def content (check : ∀ hd xs, Decidable (block hd xs)) (xs) : Decidable (Content block xs) :=
  match xs with
  | [] => .isFalse id
  | hd::xs => check hd xs

def Bound (path hd : String) (lines : List String) :=
  ∃ pair, Document (Signature false) path hd 1 pair ∧ ∀ raw ∈ lines, Symbolic (pair.2.map (·.key)) raw

instance : Decidable (Bound path hd lines) := by
  unfold Bound
  simp only [←header_iff]
  exact found _ _ (fun _ => inferInstance)

def Family (sg : Rules) (path : String) (block : String → List String → Prop) (hd : String) (xs : List String) :=
  let rows := active true xs
  Sentence sg "family-header" path hd .mixed ∧ Indented rows ∧ Content block rows ∧ Bound path hd rows

abbrev Source (sg cg : Rules) (path : String) := Family sg path (SourceAssembly sg cg path)

def family (c : Closed sg) (path : String) (check : ∀ hd xs, Decidable (block hd xs)) (hd xs) :
    Decidable (Family sg path block hd xs) :=
  letI := sentence c "family-header" path hd .mixed
  letI := content check (active true xs)
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Source.original (h : Source sg cg path hd xs) :
    Sentence sg "family-header" path hd .mixed ∧ ∃ pair head members,
      readLine (header false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
      (∀ raw ∈ head::members, Symbolic (pair.2.map (·.key)) raw) ∧ SourceAssembly sg cg path head members := by
  obtain ⟨start,_,body,params,read,known⟩ := h
  cases eq : active true xs with
  | nil => rw [eq] at body; contradiction
  | cons head rest =>
    rw [eq] at body known
    exact ⟨start,params,head,rest,header_iff.mpr read,rfl,known,body⟩

theorem Source.concrete (r : Ebnf.Reference md) (h : Source sg r.rules path hd xs)
    (silent : ∀ v ∈ xs, ¬Sentence sg "fragment-call" path v .mixed) :
    Sentence sg "family-header" path hd .mixed ∧ ∃ pair head members body last tokens,
      readLine (header false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
      (∀ raw ∈ head::members, Symbolic (pair.2.map (·.key)) raw) ∧ active true members = body ++ [last] ∧
      tokens.flatten = words false head ++ ["\n"] ++ Ebnf.Assembly.content (body.map (located path)) ++ words true last ++ ["\n"] ∧
      Ebnf.Grouped r.rules (.ref "storage-assembly") tokens := by
  obtain ⟨start,params,head,more,read,eq,known,src⟩ := h.original
  have no : ∀ v ∈ active true more, ¬Sentence sg "fragment-call" path v .mixed := by
    intro v m
    have listed : v ∈ active true xs := eq.symm ▸ List.mem_cons_of_mem head (List.mem_filter.mp m).1
    exact silent _ (List.mem_filter.mp listed).1
  obtain ⟨_,_,_,rows,words_,derives⟩ := Assembly.original r ((SourceAssembly.concrete_iff no).mp src)
  exact ⟨start,params,head,more,_,_,_,read,eq,known,rows,words_,derives⟩

end NamedAssembly

end ViveProofs.CoreSyntax.Composition
