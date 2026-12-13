-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Path.Syntax
import ViveProofs.Text.Join

/-! The component strings recovered by splitting a qualified reference
are exactly the consecutive identifiers consumed by the path reader.
This connects source tokens to selectors and import resolution. -/
namespace ViveProofs.Parser
open Vive.Surface (Token Cursor validName)

theorem no_char : s.contains c = false ↔ c ∉ (s : String).toList :=
  Text.contains_false s c

private theorem component (valid : validName word) : '.' ∉ word.toList := by
  have first : ¬Grammar.Lexical.Initial '.' := by unfold Grammar.Lexical.Initial; decide
  have other : ¬Grammar.Lexical.Subsequent '.' false := by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide
  have ok : Grammar.Lexical.Name word := (Grammar.Lexical.name_iff word).mp (Bool.and_eq_true_iff.mp valid).1
  unfold Grammar.Lexical.Name at ok
  cases text : word.toList with
  | nil => simp
  | cons x xs =>
    rw [text] at ok
    intro h
    rcases List.mem_cons.mp h with rfl | mem
    · exact first ok.1
    · exact other (ok.2 _ mem)

theorem qualified_not_name (root : String) (field : Token) (rest : List Token) :
    ¬validName (spelling root (field :: rest)) := by
  have dotted (base : String) (fields : List Token) (dot : '.' ∈ base.toList) :
      '.' ∈ (spelling base fields).toList := by
    induction fields generalizing base with
    | nil => exact dot
    | cons t ts ih => exact ih (base ++ "." ++ t.text) (by simp)
  intro name
  exact component name (dotted (root ++ "." ++ field.text) rest (by simp))

theorem split_same (h : n.contains '.' = false) : (n : String).splitOn "." = [n] :=
  (Text.splitOn_one n '.').mpr ⟨rfl,no_char.mp h⟩

theorem DeclaredFields.split (h : DeclaredFields s xs t) (root : String) :
    (spelling root xs).splitOn "." = root.splitOn "." ++ xs.map (·.text) := by
  induction h generalizing root with
  | stop => simp [spelling]
  | @cons s fs t dot name rest ih =>
    have clean := component name
    let field := (token (advance s)).text
    have snoc : (root ++ "." ++ field).splitOn "." = root.splitOn "." ++ [field] := Text.split_last root '.' clean
    change (spelling (root ++ "." ++ field) fs).splitOn "." = _
    rw [ih,snoc]
    simp [field]

theorem Path.split (h : Path s n t) :
    validName (token s).text ∧ ∃ fs, DeclaredFields (advance s) fs t ∧
      n.text.splitOn "." = (token s).text :: fs.map (·.text) := by
  obtain ⟨base,fs,read,rfl⟩ := h
  refine ⟨base,fs,read,?_⟩
  have single : (token s).text.splitOn "." = [(token s).text] :=
    (Text.splitOn_one _ '.').mpr ⟨rfl,component base⟩
  change (spelling _ fs).splitOn "." = _
  rw [read.split,single]
  rfl

theorem Path.single (h : Path s n t) (one : n.text.splitOn "." = [root]) :
    (token s).text = root ∧ validName (token s).text ∧ t = advance s := by
  obtain ⟨first,fs,read,parts⟩ := h.split
  rw [parts] at one
  obtain ⟨rfl,rest⟩ := List.cons.inj one
  cases read with
  | stop => exact ⟨rfl,first,rfl⟩
  | cons => simp at rest

theorem Path.pair (h : Path s n t) (two : n.text.splitOn "." = [root,field]) :
    (token s).text = root ∧ validName (token s).text ∧ (token (advance s)).text = "." ∧
      (token (advance (advance s))).text = field ∧ validName (token (advance (advance s))).text ∧
      t = advance (advance (advance s)) := by
  obtain ⟨first,fs,read,parts⟩ := h.split
  rw [parts] at two
  obtain ⟨rfl,rest⟩ := List.cons.inj two
  cases read with
  | stop => simp at rest
  | cons dot name tail =>
    cases tail with
    | stop => exact ⟨rfl,first,dot,by simpa using rest,name,rfl⟩
    | cons => simp at rest

end ViveProofs.Parser
