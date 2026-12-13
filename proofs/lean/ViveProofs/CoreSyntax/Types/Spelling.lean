-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Expression
import ViveProofs.Text.Compact
import ViveProofs.Text.Join

/-! Removing whitespace around the pieces of a physical type recovers
    the packed constructor and arguments. This relates the single
    physical token to the separate terminals in the reference EBNF. -/
namespace ViveProofs.CoreSyntax.Types
open Text (squeeze compact)
open Grammar.Lexical (Initial Subsequent)

theorem packed_name (h : Header.Name s) : compact s = s := Text.compact_eq _ (unspaced h)

theorem simple (h : Header.Name n) (plain : n ≠ "array") : Form n (.app n []) :=
  .named (atom h) ⟨plain,fun _ => rfl⟩ .nil

theorem packed_nat (h : Text.Natural s n) : compact s = s :=
  Text.compact_eq s fun c m => unspacedChar (.inr (.inl (h.digits c m)))

theorem packed_int (h : Text.Signed s n) : compact s = s := by
  cases h with
  | plain mag => exact packed_nat mag
  | minus mag => rw [Text.compact_append,packed_nat mag]; rfl

theorem Trimmed.compact (h : Trimmed chars s) : Text.compact s = String.mk (squeeze chars) := by
  rw [h.1]; exact congrArg String.mk (Text.squeeze_strip ..)

private theorem packed_cons (h : c.isWhitespace = false) : squeeze (c :: xs) = c :: squeeze xs := by
  simp [squeeze,h]

theorem Parts.join (p : Parts depth before chars xs) :
    String.intercalate "," (xs.map compact) = String.mk (squeeze (before ++ chars)) := by
  induction p with
  | last _ t => exact t.compact
  | more _ t rest ih =>
    rw [List.map_cons,Text.intercalate_cons _ _ _ (by simpa using rest.nonempty),t.compact,ih]
    simp only [List.nil_append,Text.squeeze_append,packed_cons (c := ',') rfl]
    apply String.ext
    simp [String.data_append]

def applied (name : String) (args : List String) : String :=
  if args.isEmpty then name else name ++ "<" ++ String.intercalate "," args ++ ">"

private theorem Constructor.compact (h : Constructor chars name) : String.mk (squeeze chars) = name := calc
  _ = Text.compact (String.mk (Text.strip chars)) := congrArg String.mk (Text.squeeze_strip ..).symm
  _ = Text.compact name := congrArg Text.compact h.2.1.symm
  _ = name := Text.compact_eq _ (symbol_unspaced h.2.2)

private theorem Head.spelling (h : Head chars n xs) :
    String.mk (squeeze chars) = applied n (xs.map compact) := by
  cases h with
  | atom valid => exact valid.compact
  | app valid args =>
    simp only [applied,List.isEmpty_iff,List.map_eq_nil_iff,args.nonempty,if_false]
    rw [← valid.compact,args.join]
    simp only [List.nil_append,Text.squeeze_append,packed_cons (c := '<') rfl,packed_cons (c := '>') rfl]
    apply String.ext
    simp [String.data_append,squeeze]

theorem Application.spelling (h : Application src n xs) :
    compact src = applied n (xs.map compact) := by
  have p := Head.spelling h
  rw [Text.squeeze_strip] at p
  exact p

private theorem Trimmed.fromSource (h : Trimmed raw val) (c : Char) (m : c ∈ val.toList) : c ∈ raw := by
  rw [h.1] at m
  exact Text.mem_strip m

private theorem Parts.fromSource (p : Parts depth before chars args) (mem : arg ∈ args) (contains : c ∈ arg.toList) :
    c ∈ before ++ chars := by
  induction p with
  | last _ val =>
    rcases List.mem_singleton.mp mem with rfl
    exact val.fromSource c contains
  | more _ val _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · rw [←List.append_assoc]
      exact List.mem_append_left _ (val.fromSource c contains)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (ih m)))

theorem Application.fromSource (p : Application src n args) (arg_ : a ∈ args) (contains : c ∈ a.toList) : c ∈ src.toList := by
  apply Text.mem_strip
  unfold Application at p
  generalize Text.strip src.toList = chars at p ⊢
  cases p with
  | atom => simp at arg_
  | app _ args =>
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (args.fromSource arg_ contains)))

end ViveProofs.CoreSyntax.Types
