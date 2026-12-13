-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Lexical
import ViveProofs.CoreSyntax.Ebnf.FrameSequence

/-! A single physical arm consists of a tag, zero or more named
    payload destinations, and one named continuation. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Record Line Result)
open Vive.Source (splitClause)
open Header (Split splitClause_iff)
open Physical.Nominal (Sections sections_iff)
open Types (Each each_iff)
namespace Variant
open Grammar (Rules Rule)
open Grammar.Rule (literal token ref many)
local infixr:60 " ⋅ " => Rule.seq

def term := ref "storage-branch"
def destination := literal "->" ⋅ token "LABEL"
def shape := token "NAME" ⋅ many (token "OPERAND-NAME") ⋅ destination
def group := term ⋅ many (literal "|" ⋅ term)

structure Schema (g : Rules) : Prop where
  branch : g.lookup "storage-branch" = some shape
  branches : g.lookup "storage-branches" = some group

instance : Decidable (Schema g) := decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.branch,h.branches⟩⟩

private theorem single : Accepts g (token "OPERAND-NAME") ws ↔ ∃ s, CoreSyntax.StorageOp.OperandName s ∧ ws = [s] := by
  rw [operandName_iff]; simp only [and_comm]

private theorem names (ws : List String) : Accepts g (many (token "OPERAND-NAME")) ws ↔ ∀ s ∈ ws, CoreSyntax.StorageOp.OperandName s := by
  have h := series (emit:=fun s => [s]) (fun ws => single (g:=g) (ws:=ws)) (ws:=ws)
  simpa using h

theorem label : Accepts g (token "LABEL") ws ↔ ∃ s, ws = [s] ∧ Header.Name s := by
  simp only [token_iff,vocabulary,Grammar.Lexical.name_iff]

private theorem ending : Accepts g destination ws ↔ ∃ s, ws = ["->",s] ∧ Header.Name s := by
  simp only [destination,keyword,label]
  constructor
  · rintro ⟨_,rfl,s,rfl,h⟩; exact ⟨s,rfl,h⟩
  · rintro ⟨s,rfl,h⟩; exact ⟨_,rfl,s,rfl,h⟩

theorem branch (schema : Schema g) : Accepts g term ws ↔ ∃ a, Named a ∧ ws = spell a := by
  rw [term,reference schema.branch,shape,name_first]
  simp only [sequence,names,ending]
  constructor
  · rintro ⟨tag,_,rfl,ok,xs,_,rfl,all,dst,rfl,name⟩
    exact ⟨(tag,xs,dst),⟨ok,all,name⟩,rfl⟩
  · rintro ⟨⟨tag,xs,dst⟩,⟨ok,all,name⟩,rfl⟩
    exact ⟨tag,_,rfl,ok,xs,_,rfl,all,dst,rfl,name⟩

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
