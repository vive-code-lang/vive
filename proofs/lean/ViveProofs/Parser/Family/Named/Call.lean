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

def Arguments (parameters : Array String) (s : Cursor) (bindings : Std.HashMap String String) (t : Cursor) :=
  ∃ values end_, Actuals false s values end_ ∧ values.length = parameters.size ∧ (token end_).text = ")" ∧
    advance end_ = t ∧ bindings = Std.HashMap.ofList (parameters.toList.zip values)

def UseSpec (fs : DeclarationFamilies) (statements : Bool) (s : Cursor) (out : Use) (t : Cursor) :=
  Prefix (invocation statements) s ∧ (name s).text = out.name ∧ fs[out.name]? = some out.family ∧
    out.family.statements = statements ∧ Arguments out.family.parameters (start s) out.bindings t

theorem call_iff : Reads (call fs stmts) s out t ↔ UseSpec fs stmts s out t := by
  cases out with
  | mk word family bindings =>
    unfold call UseSpec Prefix invocation name start
    simp only [reads_bind,reads_expect,reads_identifier,and_assoc,exists_and_left,exists_eq_left']
    by_cases same : (token (advance s)).text = word
    · subst word
      cases lk : fs[(token (advance s)).text]? with
      | none => simp
      | some f =>
        by_cases ctx : f.statements = stmts
        · simp [ctx,actuals_iff,and_assoc,exists_and_left]
          intro _ _ _
          constructor
          · rintro ⟨values,v,cells,len,close,stop,rfl,eq⟩
            exact ⟨rfl,ctx,values.toList,v,cells,len,close,stop,eq.symm⟩
          · rintro ⟨rfl,_,values,v,cells,len,close,stop,eq⟩
            exact ⟨values.toArray,v,cells,len,close,stop,rfl,eq.symm⟩
        · by_cases equal : f = family <;> simp_all
    · cases lk : fs[(token (advance s)).text]? with
      | none => simp [same]
      | some f => by_cases ctx : f.statements = stmts <;> simp [ctx,same]

theorem UseSpec.closes (h : UseSpec fs stmts s out t) : Span s t ∧ Closing ")" t := by
  obtain ⟨_,_,_,_,values,v,cells,_,close,rfl,_⟩ := h
  exact ⟨(start_span.trans cells.span).trans .advance,v,close,rfl⟩

end Declared

end ViveProofs.Parser.Family
