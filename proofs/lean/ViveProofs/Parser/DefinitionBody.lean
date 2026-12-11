-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Functions
import ViveProofs.Parser.Statement

/-! Value definitions and editor replacements share one grammar. The
    concise form records the marker as the head of its returned value. -/
namespace ViveProofs.Parser
open Vive.Surface
open Commands

inductive DefinitionBody (p : Parts) (s : Cursor) : Array Stmt → Cursor → Prop
  | braced (no : (token s).text ≠ "=>") (read : p.body s xs t) : DefinitionBody p s xs t
  | concise (arrow : (token s).text = "=>") (read : Returned p (token s) (advance s) x u) :
      DefinitionBody p s #[x] (remember x.site (token s) u)

private theorem body_iff :
    Reads Vive.Surface.Parser.valueBody s xs t ↔ DefinitionBody current s xs t := by
  simp [Vive.Surface.Parser.valueBody,reads_bind,reads_ite,reads_discard,returned_iff,
    locatedStatement_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨yes,x,u,val,rfl,rfl⟩ | ⟨no,read⟩)
    · exact .concise yes val
    · exact .braced no read
  · intro h
    cases h with
    | concise yes read => exact .inl ⟨yes,_,_,read,rfl,rfl⟩
    | braced no read => exact .inr ⟨no,read⟩

private theorem definitionBody_change (f : Change p q lo hi) :
    Lifts (DefinitionBody p) (DefinitionBody q) lo hi := by
  intro s xs t h
  cases h with
  | braced no read => exact (f.body read).map (.braced no)
  | concise yes read =>
    exact (((f.returned read).before .advance).after (remembered _ _ _)).map (.concise yes)

theorem readDefinitionBody_framed : Framed (Reads Vive.Surface.Parser.valueBody) := by
  intro s xs t read
  have f : Change current current s t :=
    ⟨Lifts.id (p := current.value) (readExpr_framed 1),
     Lifts.id (p := current.body) readBlock_framed,Lifts.id (p := current.stmt) readStmt_framed⟩
  exact (definitionBody_change f (body_iff.mp read)).span

abbrev AuthoredBody := DefinitionBody (parts Statement)

theorem definitionBody_iff (ctx : Ordinary s) :
    Reads Vive.Surface.Parser.valueBody s xs t ↔ AuthoredBody s xs t := by
  rw [body_iff]
  obtain ⟨read,tree⟩ := ctx.blocks t
  constructor
  · intro h
    have f : Change current (parts Statement) s t :=
      ⟨fun e => ⟨readExpr_framed _ e,fun a _ => (value_iff (ctx.next a) (by decide) (by decide)).mp e⟩,
       read,fun x => ⟨readStmt_framed x,fun a _ => (statement_iff (ctx.next a)).mp x⟩⟩
    exact (definitionBody_change f h).get
  · intro h
    have f : Change (parts Statement) current s t :=
      ⟨fun e => ⟨(tree.phrase false 1 e).span,fun a _ => (value_iff (ctx.next a) (by decide) (by decide)).mpr e⟩,
       tree,fun x => ⟨StatementAt.framed x,fun a _ => (statement_iff (ctx.next a)).mpr x⟩⟩
    exact (definitionBody_change f h).get

end ViveProofs.Parser
