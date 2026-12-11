-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.CoreSyntax.File.Stream
import ViveProofs.CoreSyntax.Comments.Joined
import ViveProofs.Text.Compact
import ViveProofs.Text.StripPrefix

/-! A new indented declaration can begin only at a top-level row.
    Lines inside a multiline lexical comment are kept with its
    opening row regardless of their apparent indentation. -/
namespace ViveProofs.CoreSyntax.Logical
open Text (Suffix width window)
open Vive.Source.Rows (Cursor Row topLevel indentStep)

def Leading : List Char → Prop
  | [] => False
  | c :: _ => c.isWhitespace = false ∧ c ≠ '#'

private theorem kept (h : c.isWhitespace = false) : Text.strip (c :: xs) ≠ [] := by
  intro empty
  have eq := Text.squeeze_strip (c :: xs)
  rw [empty] at eq
  simp [Text.squeeze,h] at eq

private theorem lead (h : Suffix text i (part ++ rest)) : (let r := window text i part; !r.trim.isEmpty && !r.front.isWhitespace && r.front != '#') = true ↔ Leading part := by
  dsimp only
  cases part with
  | nil =>
    have no := h.window_trim_empty.mpr (show Text.strip [] = [] from rfl)
    simp [no,Leading]
  | cons c cs =>
    rw [h.front_window]
    simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,Leading]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · rintro ⟨nws,noncomment⟩
      exact ⟨⟨Bool.eq_false_iff.mpr (mt h.window_trim_empty.mp (kept nws)),nws⟩,noncomment⟩

def Prefix (pre : String) (xs : List Char) := ∃ tail, xs = pre.toList ++ tail

private theorem absent (h : Suffix text i (part ++ rest)) (pre : String) :
    ((window text i part).dropPrefix? pre.toSubstring).isNone ↔ ¬ Prefix pre part := by
  cases eq : (window text i part).dropPrefix? pre.toSubstring with
  | none =>
    constructor
    · rintro _ ⟨tail,spelling⟩
      rw [(h.dropPrefix_window pre).mpr ⟨tail,spelling,rfl⟩] at eq
      cases eq
    · intro _; rfl
  | some next =>
    obtain ⟨tail,src,_⟩ := (h.dropPrefix_window pre).mp eq
    constructor
    · intro no; cases no
    · exact fun h => (h ⟨tail,src⟩).elim

def Top (part : List Char) := Leading part ∧ ¬Prefix "/*" part ∧ ¬Prefix "//" part

theorem topLevel_iff (h : Suffix text i (part ++ rest)) : topLevel (window text i part) ↔ Top part := by
  rw [topLevel,Bool.and_eq_true,Bool.and_eq_true,lead h,absent h,absent h,and_assoc]
  rfl

def Ready (pending : Nat) (part : List Char) := pending = 0 ∧ Top part

def Carry (pending : Nat) (part rest : List Char) (next : Nat) :=
  if pending = 0 then Comments.Extra part rest next else next = pending - 1

theorem Carry.exists (pending : Nat) (part rest : List Char) : ∃ n, Carry pending part rest n := by
  unfold Carry
  split
  · exact Comments.Extra.exists ..
  · exact ⟨_,rfl⟩

theorem indent_ready (h : Suffix text c.byte (part ++ rest)) :
    indentStep (File.row text c part) n = none ↔ Ready n part := by
  have top : topLevel (File.row text c part).slice ↔ Top part := topLevel_iff h
  cases n <;> simp [indentStep,Ready,←top]

theorem indent_carry (h : Suffix text c.byte (part ++ rest)) :
    indentStep (File.row text c part) n = some k ↔ ¬ Ready n part ∧ Carry n part rest k := by
  have top : topLevel (File.row text c part).slice ↔ Top part := topLevel_iff h
  have extra : Vive.Surface.Lexer.continued (File.row text c part).slice = k ↔ Comments.Extra part rest k := Comments.continued_iff h
  cases n <;> simp [indentStep,Ready,Carry,←top,←extra]
  exact eq_comm

end ViveProofs.CoreSyntax.Logical
