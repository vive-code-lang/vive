-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Scope

/-! A body ready for rechecking has no structural commands left
    except comparisons whose left operand is a declared word. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core

/-- Spellings expanded before or during specialization. -/
def heads := ["dispatch","taildispatch","match call","stage","ref.eq","ref.cmp","value.eq","ref.hash","value.hash","value.cmp"]

/-- A command with a structural spelling is an ordinary `value.cmp`
    whose left operand is already known to have word type. -/
def Ground (word : String → Prop) (words : List String) :=
  words.headD "" ∈ heads → ∃ out a b rest, words = "value.cmp" :: out :: a :: b :: rest ∧ word a

variable {word : String → Prop}

theorem Ground.concrete (g : Ground word ("value.cmp" :: out :: a :: b :: rest)) : word a := by
  obtain ⟨_,_,_,_,eq,h⟩ := g (by simp [heads])
  cases eq
  exact h

theorem Ground.mono (g : Ground word words) (convert : ∀ name, word name → need name) : Ground need words := by
  intro cond
  obtain ⟨d,a,b,rest,eq,h⟩ := g cond
  exact ⟨d,a,b,rest,eq,convert _ h⟩

theorem Ground.plain (fresh : words.headD "" ∉ heads) : Ground word words := fun h => (fresh h).elim

theorem Ground.order (ready : word a) : Ground word ("value.cmp" :: out :: a :: b :: rest) :=
  fun _ => ⟨_,_,_,_,rfl,ready⟩

theorem Ground.suffix (h : Ground w ws) (tail : rest.headD "" ∉ heads) : Ground w (ws ++ rest) := by
  cases ws
  · exact Ground.plain tail
  intro known
  obtain ⟨dst,a,b,xs,eq,part⟩ := h known
  rw [eq]
  exact ⟨_,_,_,_,rfl,part⟩

theorem Ground.excludes (ready : Ground w ws) (cmd : name ∈ heads) (other : name ≠ "value.cmp") :
    ws.headD "" ≠ name := by
  intro h
  obtain ⟨_,_,_,_,rfl,_⟩ := ready (h.symm ▸ cmd)
  exact other h.symm

def CommandsOf (w : String → Prop) (d : Proc) := ∀ line ∈ d.body, Ground w line.words
def Grounded (d : Proc) := CommandsOf (Visible d) d
def Draft (d : Proc) := d.nativeLeaf.isSome ∨ d.byteMap.isSome ∨ Grounded d

def Fresh (line : Line) := line.words.headD "" ∉ heads

theorem Grounded.lift (h : Grounded d) (names : layout d ⊆ layout next)
    (rows : ∀ x ∈ next.body, x ∈ d.body ∨ Fresh x) : Grounded next := by
  intro row mem
  obtain old|new := rows _ mem
  · exact (h _ old).mono (fun _ word => visible_iff.mpr (names (visible_iff.mp word)))
  exact Ground.plain new

theorem Grounded.same (h : Grounded d) (names : layout d = layout next) (body : d.body = next.body) : Grounded next :=
  h.lift (fun _ m => names ▸ m) (fun _ m => .inl (body.symm ▸ m))

end ViveProofs.Execution.Specialization
