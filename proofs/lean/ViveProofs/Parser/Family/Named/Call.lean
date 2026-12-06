-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Signature
import ViveProofs.Parser.Family.Named.Arguments

/-! An application resolves its callee in the current environment,
    checks the template context and reads one constant per formal.
    The bindings associate corresponding positions in these lists. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (DeclarationFamilies)
open Frame.DeclarationFamily (Use Operand bound call)

namespace Declared

def invocation (statements : Bool) := if statements then "expand" else "instantiate"

def paren (s : Cursor) := (token s).text == "("
def opening (s : Cursor) := if paren s then advance s else s

theorem opening_span : Span s (opening s) := by
  unfold opening; split
  · exact .advance
  · exact .refl

def Supplied (params : Array Frame.TemplateFormal) (s : Cursor) (xs : List Operand) (t : Cursor) :=
  ∃ u, Chosen (paren s) false params.toList (opening s) xs u ∧ Required (paren s) ")" u t

theorem supplied_iff : Reads (Frame.DeclarationFamily.operands params) s xs t ↔ Supplied params s xs t := by
  unfold Frame.DeclarationFamily.operands Supplied
  by_cases left : (token s).text = "("
  · simp [left,opening,paren,chosen_iff,Required,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,u,cells,close,eq,rfl⟩; exact ⟨u,cells,close,eq⟩
    · rintro ⟨u,cells,close,eq⟩; exact ⟨_,u,cells,close,eq,rfl⟩
  · have bare : ((token s).text == "(") = false := by simpa using left
    simp [left,bare,opening,paren,chosen_iff,Required,and_assoc,exists_and_left]

def Arguments (origin : Option Frame.RowOrigin) (s : Cursor) (out : Use) (t : Cursor) :=
  ∃ xs, Supplied out.family.parameters s xs t ∧ out = bound out.name out.family xs origin

def Application (origin : Option Frame.RowOrigin) (fs : DeclarationFamilies) (statements : Bool)
    (s : Cursor) (out : Use) (t : Cursor) :=
  Prefix (invocation statements) s ∧ (name s).text = out.name ∧ fs[out.name]? = some out.family ∧
    out.family.statements = statements ∧ Arguments origin (afterName s) out t

abbrev UseSpec := Application none

theorem call_under : Reads (call fs stmts origin) s out t ↔ Application origin fs stmts s out t := by
  unfold call Application Prefix invocation name afterName
  simp only [reads_bind,reads_expect,reads_identifier,and_assoc,exists_and_left,exists_eq_left']
  cases lk : fs[(token (advance s)).text]? with
  | none =>
    simp
    intro _ _ key hit
    rw [←key,lk] at hit
    cases hit
  | some f =>
    by_cases kind : f.statements = stmts
    · simp [kind,and_assoc,exists_and_left,supplied_iff]
      intro _ _
      constructor
      · rintro ⟨xs,src,rfl⟩
        exact ⟨rfl,lk,kind,xs,src,rfl⟩
      · rintro ⟨eq,hit,_,xs,src,chosen⟩
        rw [←eq,lk] at hit
        cases Option.some.inj hit
        exact ⟨xs,src,by simpa [eq] using chosen.symm⟩
    · simp [kind]
      intro _ _ eq hit ctx
      rw [←eq,lk] at hit
      exact (kind (congrArg Frame.DeclarationFamily.statements (Option.some.inj hit) |>.trans ctx)).elim

theorem call_iff : Reads (call fs stmts) s out t ↔ UseSpec fs stmts s out t := call_under

theorem Application.unmarked (h : Application origin fs stmts s out t) :
    UseSpec fs stmts s {out with keys:=[]} t := by
  obtain ⟨head,key,hit,kind,xs,cells,eq⟩ := h
  exact ⟨head,key,hit,kind,xs,cells,congrArg (fun u : Use => {u with keys:=[]}) eq⟩

end Declared

end ViveProofs.Parser.Family
