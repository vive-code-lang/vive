-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Words
import ViveProofs.CoreSyntax.Call.Invocation

/-! Exact continuation forms in the two Core reference sections. The
    ordinary edge grammar permits a single shared destination. The
    storage edge production gives both destinations after an arrow. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (literal token ref)
open Vive.Core.Check (Continuation)
local infixr:60 " ⋅ " => Rule.seq

private abbrev name := token "NAME"
private def otherwise := literal "else" ⋅ name
private def targets (shared : Bool) := literal "->" ⋅ name ⋅ if shared then Rule.optional name else name
def edges := Rule.alt (literal "?") (Rule.alt otherwise (targets true))
def storageEdges := Rule.alt otherwise (Rule.alt (targets false) (literal "?"))

structure Edges (g : Rules) : Prop where
  ordinary : g.lookup "edges" = some edges
  storage : g.lookup "storage-edges" = some storageEdges

instance : Decidable (Edges g) :=
  decidable_of_iff (g.lookup "edges" = some edges ∧ g.lookup "storage-edges" = some storageEdges)
    ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun h => ⟨h.ordinary,h.storage⟩⟩

def Named (shared : Bool) : Continuation → Prop
  | .next => False
  | .propagate => True
  | .otherwise n => Header.Name n
  | .target n => shared = true ∧ Header.Name n
  | .branch yes no => Header.Name yes ∧ Header.Name no

private theorem otherwise_iff : Accepts g otherwise ws ↔ ∃ n, ws = ["else",n] ∧ Header.Name n := by
  simp only [otherwise,keyword,name,name_iff]
  constructor
  · rintro ⟨_,rfl,n,rfl,valid⟩; exact ⟨n,rfl,valid⟩
  · rintro ⟨n,rfl,valid⟩; exact ⟨_,rfl,n,rfl,valid⟩

private theorem final_name (shared : Bool) : Accepts g (if shared then Rule.optional name else name) ws ↔
    (shared = true ∧ ws = []) ∨ ∃ n, ws = [n] ∧ Header.Name n := by
  cases shared <;> simp [optional,name,name_iff]

private theorem targets_iff : Accepts g (targets shared) ws ↔
    (∃ n, ws = ["->",n] ∧ shared = true ∧ Header.Name n) ∨
    (∃ yes no, ws = ["->",yes,no] ∧ Header.Name yes ∧ Header.Name no) := by
  simp only [targets,keyword,name,name_first,final_name]
  constructor
  · rintro ⟨_,rfl,n,_,rfl,valid,last⟩
    rcases last with ⟨allowed,rfl⟩ | ⟨y,rfl,ok⟩
    · exact .inl ⟨n,rfl,allowed,valid⟩
    · exact .inr ⟨n,y,rfl,valid,ok⟩
  · rintro (⟨n,rfl,h,valid⟩ | ⟨n,y,rfl,valid,ok⟩)
    · exact ⟨_,rfl,n,[],rfl,valid,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,rfl,n,[y],rfl,valid,.inr ⟨y,rfl,ok⟩⟩

private theorem parsed_iff : (Accepts g (literal "?") ws ∨ Accepts g otherwise ws ∨ Accepts g (targets shared) ws) ↔
    ∃ e, Continuation.parse ws = .ok e ∧ Named shared e := by
  rw [literal_iff,otherwise_iff,targets_iff]
  constructor
  · rintro (rfl | ⟨n,rfl,valid⟩ | ⟨n,rfl,allowed,valid⟩ | ⟨n,y,rfl,valid,ok⟩)
    · exact ⟨.propagate,rfl,trivial⟩
    · exact ⟨.otherwise n,rfl,valid⟩
    · exact ⟨.target n,rfl,allowed,valid⟩
    · exact ⟨.branch n y,rfl,valid,ok⟩
  · rintro ⟨e,read,valid⟩
    rw [Call.continuation_iff.mp read]
    cases e with
    | next => contradiction
    | propagate => exact .inl rfl
    | otherwise n => exact .inr (.inl ⟨n,rfl,valid⟩)
    | target n => exact .inr (.inr (.inl ⟨n,rfl,valid⟩))
    | branch n y => exact .inr (.inr (.inr ⟨n,y,rfl,valid⟩))

theorem edges_iff (linked : Edges g) : Accepts g (ref "edges") ws ↔
    ∃ e, Continuation.parse ws = .ok e ∧ Named true e := by
  rw [reference linked.ordinary,edges,choice,choice,parsed_iff]

theorem storage_edges_iff (linked : Edges g) : Accepts g (ref "storage-edges") ws ↔
    ∃ e, Continuation.parse ws = .ok e ∧ Named false e := by
  rw [reference linked.storage,storageEdges,choice,choice,← parsed_iff (g := g)]
  simp [or_assoc, or_comm, or_left_comm]

end ViveProofs.CoreSyntax.Ebnf
