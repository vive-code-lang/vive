-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.Parser.Family.Assembly.Rebind

/-! A named declaration family can contain a physical assembly
    procedure. Its header binds the names of the interpolation
    plan. Each target section can include Surface fragment calls.
    A body free of those calls derives the full Core production. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Parser.Family.Assembly (Symbolic)
open Parser.Family.Declared (Document Signature header_iff)
open Vive.Surface.Frame.DeclarationFamily (header readLine)
namespace NamedAssembly

def Content (sg cg : Rules) (path : String) : List String → Prop
  | [] => False
  | hd::xs => SourceAssembly sg cg path hd xs

def content (c : Closed sg) (r : Ebnf.Reference md) (path xs) : Decidable (Content sg r.rules path xs) :=
  match xs with
  | [] => .isFalse id
  | hd::xs => mixedAssembly c r path hd xs

def Bound (path hd : String) (lines : List String) :=
  ∃ pair, Document (Signature false) path hd 1 pair ∧ ∀ raw ∈ lines, Symbolic pair.2 raw

instance : Decidable (Bound path hd lines) := by
  unfold Bound
  simp only [←header_iff]
  exact found _ _ (fun _ => inferInstance)

def Source (sg cg : Rules) (path hd : String) (xs : List String) :=
  let rows := active true xs
  Sentence sg "family-header" path hd .mixed ∧ Indented rows ∧ Content sg cg path rows ∧ Bound path hd rows

def source (c : Closed sg) (r : Ebnf.Reference md) (path hd xs) : Decidable (Source sg r.rules path hd xs) :=
  letI := sentence c "family-header" path hd .mixed
  letI := content c r path (active true xs)
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Source.original (h : Source sg cg path hd xs) :
    Sentence sg "family-header" path hd .mixed ∧ ∃ pair head members,
      readLine (header false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
      (∀ raw ∈ head::members, Symbolic pair.2 raw) ∧ SourceAssembly sg cg path head members := by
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
      (∀ raw ∈ head::members, Symbolic pair.2 raw) ∧ active true members = body ++ [last] ∧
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
