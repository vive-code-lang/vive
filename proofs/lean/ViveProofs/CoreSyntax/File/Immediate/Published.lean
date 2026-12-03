-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Header

/-! Physical one-line declarations are published immediately. A
    foreign or method header first acquires its parsed signature. -/
namespace ViveProofs.CoreSyntax.File.Immediate
open Vive.Source (Declaration Line Procedure)
open Vive.Surface.Frame (TypeNames)

def Block (d : Declaration) := ∃ k ∈ ["proc","frame","table","asm"], d.words.head? = some k

def External (d : Declaration) := ∃ k ∈ ["method","foreign"], d.words.head? = some k

inductive Published (types : TypeNames) (line : Line) : Declaration → Prop
  | raw (plain : ¬External (types.declaration (File.header line))) :
      Published types line (types.declaration (File.header line))
  | indexed (external : External (File.header line)) (syntax_ : Header.Declared line.words p) :
      Published types line (types.declaration (annotated line p))

theorem Published.external (pub : Published types line d) (kind : External d) :
    ∃ p, External (File.header line) ∧ Header.Declared line.words p ∧ d = types.declaration (annotated line p) := by
  cases pub with
  | raw no => contradiction
  | indexed e s => exact ⟨_,e,s,rfl⟩

theorem Published.header (pub : Published {} line d) : d.header = line := by
  cases pub <;> rfl

theorem Block.rewritten (h : Block d) (env : TypeNames) : Block (env.coreBody d) := by
  unfold Block Declaration.words
  rw [Names.header]; exact h

theorem Block.extended (h : Block d) : Block (File.extended d ln) := h

theorem finished (h : Vive.Source.Blocks.finishBlock src owner = .ok m) (block : Block owner)
    (mem : d ∈ m.declarations.toList) (single : ¬Block d) : d ∈ src.declarations.toList := by
  unfold Vive.Source.Blocks.finishBlock at h
  split at h
  · obtain ⟨_,_,last⟩ := Vive.Core.Result.bind_ok h
    cases last
    simp only [Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with (prev | rfl) | rfl
    · exact prev
    all_goals
      apply False.elim
      apply single
      refine ⟨"table",by simp,?_⟩
      cases priv : owner.isPrivate <;> simp [Declaration.words,Line.words,Vive.Source.Instruction.words,priv]
  · cases h
    simp only [Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    exact mem.resolve_right (fun e => single (e.symm ▸ block))

end ViveProofs.CoreSyntax.File.Immediate
