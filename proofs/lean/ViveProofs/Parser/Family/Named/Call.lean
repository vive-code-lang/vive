-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Named.Signature
import ViveProofs.Parser.Family.Named.Range

/-! An application resolves its callee in the current environment,
    checks the template context and reads one constant per formal.
    The bindings associate corresponding positions in these lists. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (TemplateScope)
open Frame.DeclarationFamily (Use Operand bound call)

namespace Declared

def invocation (statements : Bool) := if statements then "expand" else "instantiate"

def paren (s : Cursor) := (token s).text == "("
def opening (s : Cursor) := if paren s then advance s else s

theorem opening_span : Span s (opening s) := by
  unfold opening; split
  · exact .advance
  · exact .refl

def Supplied (origin : Option Frame.RowOrigin) (params : Array Frame.TemplateFormal) (s : Cursor) (xs : List Operand) (t : Cursor) :=
  ∃ u, Arranged origin (paren s) params.toList (opening s) xs u ∧ Required (paren s) ")" u t

theorem supplied_iff : Reads (Frame.DeclarationFamily.operands params origin) s xs t ↔ Supplied origin params s xs t := by
  unfold Frame.DeclarationFamily.operands Supplied
  by_cases left : (token s).text = "("
  · simp [left,opening,paren,arranged_iff,Required,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,u,cells,close,eq,rfl⟩; exact ⟨u,cells,close,eq⟩
    · rintro ⟨u,cells,close,eq⟩; exact ⟨_,u,cells,close,eq,rfl⟩
  · have bare : ((token s).text == "(") = false := by simpa using left
    simp [left,bare,opening,paren,arranged_iff,Required,and_assoc,exists_and_left]

def Arguments (origin : Option Frame.RowOrigin) (s : Cursor) (out : Use) (t : Cursor) :=
  ∃ xs, Supplied origin out.family.parameters s xs t ∧ out = bound out.name out.family xs origin

def Bound (origin : Option Frame.RowOrigin) (fs : TemplateScope) (statements : Bool)
    (name : Token) (s : Cursor) (out : Use) (t : Cursor) :=
  name.text = out.name ∧ fs.at? s.path origin name = some out.family ∧
    out.family.statements = statements ∧ Arguments origin s out t

private theorem bound_iff {name : Token} : Reads (Frame.DeclarationFamily.applyTemplate fs kind origin name) s out t ↔
    Bound origin fs kind name s out t := by
  unfold Frame.DeclarationFamily.applyTemplate Bound
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left',exists_eq_left]
  cases hit : fs.at? s.path origin name with
  | none => simp
  | some f =>
    by_cases context : f.statements = kind
    · simp [context,supplied_iff,and_assoc,exists_and_left]
      constructor
      · rintro ⟨xs,read,rfl⟩; exact ⟨rfl,rfl,context,xs,read,rfl⟩
      · rintro ⟨eq,rfl,_,xs,read,chosen⟩
        exact ⟨xs,read,by simpa [eq] using chosen.symm⟩
    · simp [context]; rintro _ rfl ctx; contradiction

def Application (origin : Option Frame.RowOrigin) (fs : TemplateScope) (statements : Bool)
    (s : Cursor) (out : Use) (t : Cursor) :=
  (token s).text = invocation statements ∧ ∃ name u, Path (advance s) name u ∧ Bound origin fs statements name u out t

abbrev UseSpec := Application none

theorem call_under : Reads (call fs stmts origin) s out t ↔ Application origin fs stmts s out t := by
  simp [call,Application,invocation,reference_iff,bound_iff,and_assoc,exists_and_left]

theorem call_iff : Reads (call fs stmts) s out t ↔ UseSpec fs stmts s out t := call_under

end Declared

end ViveProofs.Parser.Family
