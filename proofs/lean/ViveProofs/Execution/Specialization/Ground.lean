-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Scope
import ViveProofs.CoreSyntax.Decode.Words

/-! A body ready for rechecking has no structural commands left
    except ordering and equality of words. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core

/-- Spellings expanded before or during specialization. -/
def heads := ["dispatch","taildispatch","match call","stage","ref.eq","ref.cmp","value.eq","ref.hash","value.hash","value.cmp"]

/-- Only a word relation can keep a structural spelling after lowering.
    A guard needs two distinct words before the edge delimiter. -/
def Ground (word : String → Prop) (words : List String) :=
  words.headD "" ∈ heads → match words with
    | "value.cmp" :: _ :: a :: _ :: _ => word a
    | "value.eq" :: a :: b :: _ => CoreSyntax.Decode.operand b → word a ∧ word b ∧ a ≠ b
    | _ => False

variable {word : String → Prop}

theorem Ground.concrete (g : Ground word ("value.cmp" :: out :: a :: b :: rest)) : word a := g (by simp [heads])

theorem Ground.tested (g : Ground word ("value.eq" :: a :: b :: rest)) (arg : CoreSyntax.Decode.operand b) :
    word a ∧ word b ∧ a ≠ b := g (by simp [heads]) arg

theorem Ground.mono (g : Ground word words) (convert : ∀ name, word name → need name) : Ground need words := by
  intro h
  specialize g h
  split at g
  · exact convert _ g
  · intro arg
    obtain ⟨a,b,ne⟩ := g arg
    exact ⟨convert _ a,convert _ b,ne⟩
  · contradiction

theorem Ground.plain (fresh : words.headD "" ∉ heads) : Ground word words := fun h => (fresh h).elim

theorem Ground.order (ready : word a) : Ground word ("value.cmp" :: out :: a :: b :: rest) := fun _ => ready

theorem Ground.equal (ready : word a ∧ word b) (ne : a ≠ b) : Ground word ("value.eq" :: a :: b :: rest) :=
  fun _ _ => ⟨ready.1,ready.2,ne⟩

theorem Ground.suffix (h : Ground w ws) (tail : rest.headD "" ∉ heads) : Ground w (ws ++ rest) := by
  cases ws
  · exact Ground.plain tail
  intro known
  specialize h known
  split at h <;> first | contradiction | (rename_i eq; rw [eq]; exact h)

theorem Ground.excludes (ready : Ground w ws) (cmd : name ∈ heads) (other : name ≠ "value.cmp" ∧ name ≠ "value.eq") :
    ws.headD "" ≠ name := by
  intro h
  specialize ready (h.symm ▸ cmd)
  split at ready <;> simp_all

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
