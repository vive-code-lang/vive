-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Words
import ViveProofs.CoreSyntax.View.Form

/-! The two productions needed to read a complete scoped view. The
    linking condition checks the parsed rules in the published table.
    Other productions can be added independently. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (literal ref token)
local infixr:60 " ⋅ " => Rule.seq

abbrev nat := token "NAT"
def accessRule := Rule.alt (literal "read") (literal "write")
def subtree (rest : Rule) := ref "view-program" ⋅ rest
def region (rest : Rule) := ref "access" ⋅ nat ⋅ nat ⋅ rest
def child (rest : Rule) := region (subtree rest)
def pair (part : Rule → Rule) := literal "(" ⋅ part (literal ")" ⋅ literal "(" ⋅ part (literal ")"))
private def load := literal "load" ⋅ nat
private def store := literal "store" ⋅ nat ⋅ nat

def viewRule :=
  Rule.alt (literal "skip") <|
  Rule.alt load <|
  Rule.alt store <|
  Rule.alt (literal "seq" ⋅ pair subtree) (literal "fork" ⋅ pair child)

structure Views (g : Rules) : Prop where
  access : g.lookup "access" = some accessRule
  program : g.lookup "view-program" = some viewRule

instance : Decidable (Views g) :=
  decidable_of_iff (g.lookup "access" = some accessRule ∧ g.lookup "view-program" = some viewRule)
    ⟨fun ⟨a,p⟩ => ⟨a,p⟩, fun h => ⟨h.access,h.program⟩⟩

abbrev Tree (g : Rules) := Accepts g (ref "view-program")
def LoanTree (g : Rules) (tokens : List String) := ∃ header loan tree,
  tokens = header ++ tree ∧ View.Region header loan ∧ Tree g tree

private def Begins (g : Rules) (form : Rule → Rule) (head : List String → Prop) :=
  ∀ rest ws, Accepts g (form rest) ws ↔ ∃ xs ys, ws = xs ++ ys ∧ head xs ∧ Accepts g rest ys

private theorem access_iff (linked : Views g) :
    Accepts g (ref "access") words ↔ ∃ mode, words = [View.access mode] := by
  rw [reference linked.access,accessRule,choice,literal_iff,literal_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨.read,rfl⟩
    · exact ⟨.write,rfl⟩
  · rintro ⟨mode,rfl⟩; cases mode
    · exact .inl rfl
    · exact .inr rfl

private theorem region_first (linked : Views g) : Begins g region (fun xs => ∃ loan, View.Region xs loan) := by
  intro rest ws
  rw [region,sequence]
  simp only [access_iff linked,nat,number_first]
  constructor
  · rintro ⟨_,_,rfl,⟨mode,rfl⟩,lo,_,_,rfl,x,len,_,ts,rfl,n,tail⟩
    exact ⟨[View.access mode,lo,len],ts,rfl,⟨_,.known (mode := mode) x n⟩,tail⟩
  · rintro ⟨_,ts,rfl,⟨_,h⟩,tail⟩
    cases h with
    | @known raw _ size _ mode x n =>
      exact ⟨[View.access mode],raw :: size :: ts,rfl,⟨mode,rfl⟩,raw,_,_,rfl,x,size,_,ts,rfl,n,tail⟩

private theorem subtree_first (g : Rules) : Begins g subtree (Tree g) := fun _ _ => sequence

private theorem child_first (linked : Views g) : Begins g child (LoanTree g) := by
  intro rest ws
  rw [child,region_first linked]
  constructor
  · rintro ⟨header,_,rfl,⟨loan,head⟩,d⟩
    obtain ⟨tree,tail,rfl,t,last⟩ := sequence.mp d
    exact ⟨header ++ tree,tail,(List.append_assoc ..).symm,⟨header,loan,tree,rfl,head,t⟩,last⟩
  · rintro ⟨_,tail,rfl,⟨header,loan,tree,rfl,h,body⟩,d⟩
    exact ⟨header,tree ++ tail,List.append_assoc ..,⟨loan,h⟩,.seq body d⟩

def Pair (part : List String → Prop) (words : List String) :=
  ∃ xs ys, words = ["("] ++ xs ++ [")","("] ++ ys ++ [")"] ∧ part xs ∧ part ys

private theorem pair_iff (h : Begins g part body) : Accepts g (pair part) ws ↔ Pair body ws := by
  unfold Begins at h
  simp only [pair,keyword,h,literal_iff]
  constructor
  · rintro ⟨_,rfl,xs,_,rfl,l,_,rfl,_,rfl,ys,_,rfl,r,rfl⟩
    exact ⟨xs,ys,by simp [List.append_assoc],l,r⟩
  · rintro ⟨xs,ys,rfl,l,r⟩
    refine ⟨_,?_,xs,_,rfl,l,_,rfl,_,rfl,ys,_,rfl,r,rfl⟩
    simp [List.append_assoc]

private theorem load_iff : Accepts g load ws ↔ ∃ raw i, ws = ["load",raw] ∧ Text.Natural raw i := by
  simp only [load,keyword,nat,number_iff]
  constructor
  · rintro ⟨_,rfl,raw,i,rfl,h⟩; exact ⟨raw,i,rfl,h⟩
  · rintro ⟨raw,i,rfl,h⟩; exact ⟨_,rfl,raw,i,rfl,h⟩

private theorem store_iff : Accepts g store ws ↔
    ∃ raw i text n, ws = ["store",raw,text] ∧ Text.Natural raw i ∧ Text.Natural text n := by
  simp only [store,keyword,nat,number_first,number_iff]
  constructor
  · rintro ⟨_,rfl,raw,i,_,rfl,index,text,n,rfl,value⟩
    exact ⟨raw,i,text,n,rfl,index,value⟩
  · rintro ⟨raw,i,text,n,rfl,index,value⟩
    exact ⟨_,rfl,raw,i,_,rfl,index,text,n,rfl,value⟩

def Node (g : Rules) (ws : List String) :=
  ws = ["skip"] ∨
  (∃ raw i, ws = ["load",raw] ∧ Text.Natural raw i) ∨
  (∃ raw i text n, ws = ["store",raw,text] ∧ Text.Natural raw i ∧ Text.Natural text n) ∨
  (∃ args, ws = "seq" :: args ∧ Pair (Tree g) args) ∨
  (∃ args, ws = "fork" :: args ∧ Pair (LoanTree g) args)

theorem node_iff (linked : Views g) : Tree g ws ↔ Node g ws := by
  unfold Tree
  rw [reference linked.program]
  simp only [viewRule,choice,literal_iff,keyword,load_iff,store_iff,
    pair_iff (subtree_first g),pair_iff (child_first linked),Node]

end ViveProofs.CoreSyntax.Ebnf

