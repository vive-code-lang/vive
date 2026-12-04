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

private theorem retained (h : Subsequent c true) : c.isWhitespace = false := by
  apply Bool.eq_false_iff.mpr
  intro space
  simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at space
  rcases space with (((rfl | rfl) | rfl) | rfl) <;> unfold Subsequent Initial at h <;> contradiction

theorem unspaced (h : Header.Name n) : ∀ c ∈ n.toList, c.isWhitespace = false := by
  intro c m
  apply retained
  exact Classical.byContradiction fun bad => h.excludes bad m

theorem packed_name (h : Header.Name s) : compact s = s := Text.compact_eq _ (unspaced h)

theorem strip_eq {xs : List Char} (h : ∀ c ∈ xs, c.isWhitespace = false) : Text.strip xs = xs := by
  have noDrop (xs : List Char) (ok : ∀ c ∈ xs, c.isWhitespace = false) : xs.dropWhile Char.isWhitespace = xs := by
    cases xs with
    | nil => rfl
    | cons c cs => simp [ok c List.mem_cons_self]
  have back : ∀ c ∈ xs.reverse, c.isWhitespace = false := by simpa using h
  rw [Text.strip,noDrop _ h,Text.dropEnd,noDrop _ back,List.reverse_reverse]

theorem strip_name (h : Header.Name s) : Text.strip s.toList = s.toList := strip_eq (unspaced h)

theorem atom (h : Header.Name n) : Application n n [] := by
  unfold Application
  rw [strip_name h]
  apply Head.atom
  · rintro ⟨xs,eq⟩
    have clean := h.excludes (c := '.') (by unfold Subsequent Initial; decide)
    rw [eq] at clean
    exact clean (List.mem_append.mpr (.inl (by decide)))
  · exact ⟨h.excludes (by unfold Subsequent Initial; decide),by rw [strip_name h]; rfl,h⟩

theorem simple (h : Header.Name n) (plain : n ≠ "array") : Form n (.app n []) :=
  .named (atom h) ⟨plain,fun _ => rfl⟩ .nil

theorem packed_nat (h : Text.Natural s n) : compact s = s :=
  Text.compact_eq s fun c m => retained (.inr (.inl (h.digits c m)))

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
  _ = name := packed_name h.2.2

def Dotted (source name : String) (xs : List String) :=
  ∃ child, name = "slice" ∧ xs = [child] ∧ source = "slice." ++ compact child

private theorem Head.spelling (h : Head chars n xs) :
    String.mk (squeeze chars) = applied n (xs.map compact) ∨
      '.' ∈ chars ∧ Dotted (String.mk (squeeze chars)) n xs := by
  cases h with
  | @slice tail =>
    refine .inr ⟨by simp, String.mk tail, rfl, rfl, ?_⟩
    rw [Text.squeeze_append]
    rfl
  | atom _ valid => exact .inl valid.compact
  | app _ valid args =>
    apply Or.inl
    simp only [applied,List.isEmpty_iff,List.map_eq_nil_iff,args.nonempty,if_false]
    rw [← valid.compact,args.join]
    simp only [List.nil_append,Text.squeeze_append,packed_cons (c := '<') rfl,packed_cons (c := '>') rfl]
    apply String.ext
    simp [String.data_append,squeeze]

theorem Application.spelling (h : Application src n xs) :
    compact src = applied n (xs.map compact) ∨ '.' ∈ src.toList ∧ Dotted (compact src) n xs := by
  have p := Head.spelling h
  rw [Text.squeeze_strip] at p
  rcases p with plain | ⟨dot,short⟩
  · exact .inl plain
  · exact .inr ⟨Text.mem_strip dot,short⟩

theorem Application.spell (h : Application src n xs) (ordinary : '.' ∉ src.toList) :
    compact src = applied n (xs.map compact) :=
  h.spelling.resolve_right (fun dot => ordinary dot.1)

theorem Application.explicit (h : Application src n xs) (other : n ≠ "slice") :
    compact src = applied n (xs.map compact) :=
  h.spelling.resolve_right (fun ⟨_,_,name,_⟩ => other name)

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
  | slice =>
    rcases List.mem_singleton.mp arg_ with rfl
    exact List.mem_append_right _ contains
  | atom => simp at arg_
  | app _ _ args =>
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (args.fromSource arg_ contains)))

end ViveProofs.CoreSyntax.Types
