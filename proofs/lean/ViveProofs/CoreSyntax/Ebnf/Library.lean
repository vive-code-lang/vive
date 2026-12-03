-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Form
import ViveProofs.CoreSyntax.Ebnf.Instructions

/-! The C-LEX-001 library-op production and the physical protocol
    reader recognize the same source operations. Its concrete forms
    include each slot operand and the decimal publication payload. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal token ref)
open Vive.Std (Library)
open Vive.Std.Primitives (lower)
local infixr:50 " ∥ " => Rule.alt
local infixr:60 " ⋅ " => Rule.seq

def alternatives : (ws : List String) → ws ≠ [] → Rule
  | [], h => (h rfl).elim
  | [x], _ => literal x
  | x::y::ys, _ => literal x ∥ alternatives (y::ys) (by simp)

theorem alternatives_iff {names : List String} {nonempty : names ≠ []} :
    Accepts g (alternatives names nonempty) ws ↔ ∃ n ∈ names, ws = [n] := by
  induction names with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [alternatives,literal_iff]
    | cons y ys =>
      rw [alternatives,choice,ih,literal_iff]
      simp

def libraryOp :=
  alternatives Protocol.slotCommands (by decide) ⋅ token "NAME" ∥
  literal "publication.publish" ⋅ token "NAT" ∥
  alternatives Protocol.commands (by decide)

abbrev LibraryRule (g : Rules) := g.lookup "library-op" = some libraryOp

namespace LibraryRule

theorem source_iff (link : LibraryRule g) : Accepts g (ref "library-op") ws ↔ Protocol.Form ws := by
  rw [reference link]
  simp only [libraryOp,choice,sequence,alternatives_iff,literal_iff,name_iff,number_iff]
  constructor
  · rintro (⟨_,_,rfl,⟨n,lookup,rfl⟩,x,rfl,ok⟩ | ⟨_,_,rfl,rfl,raw,_,rfl,valid⟩ | ⟨_,mem,rfl⟩)
    · exact .slot lookup ok
    · exact .publish valid
    · exact .action mem
  · intro h
    cases h with
    | @slot k n found arg => exact .inl ⟨[k],[n],rfl,⟨k,found,rfl⟩,n,rfl,arg⟩
    | @publish t v raw => exact .inr (.inl ⟨_,[t],rfl,rfl,t,v,rfl,raw⟩)
    | action mem => exact .inr (.inr ⟨_,mem,rfl⟩)

theorem lower_iff (link : LibraryRule g) :
    Accepts g (ref "library-op") ws ↔ ∃ slots op, Protocol.Names slots ∧ lower Library.all slots ws = .ok op :=
  (source_iff link).trans Protocol.form_iff

theorem scoped_iff (link : LibraryRule g) (names : Protocol.Operand ws) :
    lower imports slots ws = .ok op ↔
      Accepts g (ref "library-op") ws ∧ Protocol.Command slots ws op ∧ op.library ∈ imports := by
  rw [Protocol.lower_iff]
  exact ⟨fun done => ⟨(source_iff link).mpr (done.1.form names),done⟩,And.right⟩

theorem included (link : LibraryRule g) (forms : Supplies g instructions) (edges : Edges g)
    (syntax_ : Protocol.Form ws) (targets : edge = .next ∨ Named true edge) :
    Accepts g (ref "instruction") (ws ++ edge.words) := by
  apply primitive_included forms edges _ _ targets
  exact forms "primitive" (ref "library-op") (by simp [instructions]) vocabulary ((source_iff link).mpr syntax_)

theorem resolved (link : LibraryRule g) (forms : Supplies g instructions) (edges : Edges g)
    (cut : Cut Decode.operand line.words (Protocol.qualified lib verb :: args) edge.words)
    (ordinary : line.literalTable = none) (source : Protocol.Operand (Protocol.qualified lib verb :: args))
    (targets : edge = .next ∨ Named true edge)
    (read : Vive.Core.Check.resolveLine p s labels size pc line none = .ok ins) :
    Accepts g (ref "instruction") line.words := by
  obtain ⟨_,cmd,_⟩ := (Protocol.instruction_iff cut ordinary).mp read
  rw [cut.source]
  exact link.included forms edges (cmd.form source) targets

end LibraryRule
end ViveProofs.CoreSyntax.Ebnf

