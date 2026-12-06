-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Signature
import ViveProofs.Parser.Family.Named.Arguments

/-! An application resolves its callee in the current environment,
    checks the template context and reads one constant per formal.
    The bindings associate corresponding positions in these lists. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (DeclarationFamilies)
open Frame.DeclarationFamily (Use call)

namespace Declared

def invocation (statements : Bool) := if statements then "expand" else "instantiate"

def paren (s : Cursor) := (token s).text == "("
def opening (s : Cursor) := if paren s then advance s else s

theorem opening_span : Span s (opening s) := by
  unfold opening; split
  · exact .advance
  · exact .refl

def Supplied (params : Array String) (origin : Option Frame.RowOrigin) (s : Cursor)
    (values : List String) (keys : Frame.LocalKeys) (t : Cursor) :=
  ∃ u, Actuals (paren s) false (opening s) values u ∧ values.length = params.size ∧
    Marks.Issued (paren s) origin params (opening s) values keys u ∧ Required (paren s) ")" u t

theorem supplied_iff : Reads (Frame.DeclarationFamily.operands params origin) s (values,keys) t ↔
    Supplied params origin s values.toList keys t := by
  unfold Frame.DeclarationFamily.operands Supplied
  by_cases h : (token s).text = "("
  · simp [h,opening,paren,Marks.supplied_iff,Required,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,_,u,cells,n,m,close,eq,rfl,rfl⟩; exact ⟨u,cells,n,m,close,eq⟩
    · rintro ⟨u,cells,n,m,close,eq⟩; exact ⟨_,_,u,cells,n,m,close,eq,rfl,rfl⟩
  · have bare : ((token s).text == "(") = false := by simpa using h
    simp [h,bare,opening,paren,Marks.supplied_iff,Required,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,_,u,cells,n,m,rfl,rfl,eq⟩; exact ⟨u,cells,n,m,eq⟩
    · rintro ⟨u,cells,n,m,eq⟩; exact ⟨_,_,u,cells,n,m,rfl,rfl,eq⟩

def Arguments (parameters : Array String) (s : Cursor) (bindings : Std.HashMap String String)
    (t : Cursor) (origin : Option Frame.RowOrigin) (keys : Frame.LocalKeys) :=
  ∃ values, Supplied parameters origin s values keys t ∧ bindings = Std.HashMap.ofList (parameters.toList.zip values)

def Application (origin : Option Frame.RowOrigin) (fs : DeclarationFamilies) (statements : Bool)
    (s : Cursor) (out : Use) (t : Cursor) :=
  Prefix (invocation statements) s ∧ (name s).text = out.name ∧ fs[out.name]? = some out.family ∧
    out.family.statements = statements ∧ Arguments out.family.parameters (afterName s) out.bindings t origin out.keys

abbrev UseSpec := Application none

theorem call_under : Reads (call fs stmts origin) s out t ↔ Application origin fs stmts s out t := by
  cases out with
  | mk word family bindings keys =>
    unfold call Application Prefix invocation name afterName
    simp only [reads_bind,reads_expect,reads_identifier,and_assoc,exists_and_left,exists_eq_left']
    by_cases same : (token (advance s)).text = word
    · subst word
      cases lk : fs[(token (advance s)).text]? with
      | none => simp
      | some f =>
        by_cases ctx : f.statements = stmts
        · simp [ctx,and_assoc,exists_and_left,supplied_iff]
          intro _ _
          constructor
          · rintro ⟨values,roles,h,rfl,eq,rfl⟩
            exact ⟨rfl,ctx,values.toList,h,eq.symm⟩
          · rintro ⟨rfl,_,values,cells,eq⟩
            exact ⟨values.toArray,keys,cells,rfl,eq.symm,rfl⟩
        · by_cases equal : f = family <;> simp_all
    · cases lk : fs[(token (advance s)).text]? with
      | none => simp [same]
      | some f => by_cases ctx : f.statements = stmts <;> simp [ctx,same]

theorem call_iff : Reads (call fs stmts) s out t ↔ UseSpec fs stmts s out t := call_under

theorem Application.unmarked (h : Application origin fs stmts s out t) :
    UseSpec fs stmts s {out with keys:=[]} t := by
  obtain ⟨head,key,hit,kind,values,⟨last,cells,len,_,close⟩,eq⟩ := h
  exact ⟨head,key,hit,kind,values,⟨last,cells,len,rfl,close⟩,eq⟩

end Declared

end ViveProofs.Parser.Family
