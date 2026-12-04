-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.Parser.Family.Assembly.Rebind

/-! A named declaration family can contain a physical assembly
    procedure. Its header binds the names of the interpolation
    plan. The original indented rows derive a complete target
    section sequence before worker instantiation. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules Sentence)
open Parser.Family.Assembly (Symbolic)
open Parser.Family.Declared (Document Signature header_iff)
open Vive.Surface.Frame.DeclarationFamily (header readLine)
namespace NamedAssembly

def Content (cg : Rules) : List String → Prop
  | [] => False
  | hd::xs => Assembly cg (Member cg) hd xs

def content (r : Ebnf.Reference md) (xs) : Decidable (Content r.rules xs) :=
  match xs with
  | [] => .isFalse id
  | hd::xs => assembly r (Member r.rules) hd xs

def Bound (path hd : String) (lines : List String) :=
  ∃ pair, Document (Signature false) path hd 1 pair ∧ ∀ raw ∈ lines, Symbolic pair.2 raw

instance : Decidable (Bound path hd lines) := by
  unfold Bound
  simp only [←header_iff]
  exact found _ _ (fun _ => inferInstance)

def Source (sg cg : Rules) (path hd : String) (xs : List String) :=
  let rows := active true xs
  Sentence sg "family-header" path hd .mixed ∧ Indented rows ∧ Content cg rows ∧ Bound path hd rows

def source (c : Closed sg) (r : Ebnf.Reference md) (path hd xs) : Decidable (Source sg r.rules path hd xs) :=
  letI := sentence c "family-header" path hd .mixed
  letI := content r (active true xs)
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Source.original (r : Ebnf.Reference md) (h : Source sg r.rules path hd xs) :
    Sentence sg "family-header" path hd .mixed ∧ ∃ pair head members body last tokens,
      readLine (header false) path hd 1 = .ok pair ∧ active true xs = head :: members ∧
      (∀ raw ∈ head::members, Symbolic pair.2 raw) ∧ active true members = body ++ [last] ∧
      tokens.flatten = words false head ++ ["\n"] ++ Ebnf.Assembly.content (body.map (located path)) ++ words true last ++ ["\n"] ∧
      Ebnf.Grouped r.rules (.ref "storage-assembly") tokens := by
  obtain ⟨start,_,body,params,read,known⟩ := h
  cases eq : active true xs with
  | nil => rw [eq] at body; contradiction
  | cons head rest =>
    rw [eq] at body known
    obtain ⟨_,_,_,rows,words_,derives⟩ := Assembly.original r body
    exact ⟨start,params,head,rest,_,_,_,header_iff.mpr read,rfl,known,rows,words_,derives⟩

end NamedAssembly

end ViveProofs.CoreSyntax.Composition
