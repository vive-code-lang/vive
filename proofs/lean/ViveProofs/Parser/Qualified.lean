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
  have ok := (Grammar.Lexical.name_iff word).mp (Bool.and_eq_true_iff.mp valid).1
  exact ok.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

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

private theorem splitFields (h : Links allowed s xs t) (root : String) (view : Token → String)
    (name_ : ∀ u, allowed u (token u).text → '.' ∉ (view (token u)).toList) :
    (xs.foldl (fun n x => n ++ "." ++ view x) root).splitOn "." = root.splitOn "." ++ xs.map view := by
  induction h generalizing root with
  | stop => simp
  | @cons s fs t dot name rest ih =>
    let field := view (token (advance s))
    have snoc : (root ++ "." ++ field).splitOn "." = root.splitOn "." ++ [field] :=
      Text.split_last root '.' (name_ _ name)
    rw [List.foldl_cons,ih,snoc]
    simp [field]

theorem DeclaredFields.split (h : DeclaredFields s xs t) (root : String) :
    (spelling root xs).splitOn "." = root.splitOn "." ++ xs.map (·.text) :=
  splitFields h root (·.text) (fun _ name => component name)

private theorem undotted (label : CatalogLabel s) : '.' ∉ (token s).operandName.unquoted.text.toList :=
  Grammar.Lexical.Name.excludes label.physical (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem Path.split (h : Path s n t) :
    CatalogLabel s ∧ ∃ fs, CatalogFields (advance s) fs t ∧
      n.text.splitOn "." = (token s).operandName.unquoted.text :: fs.map (·.operandName.unquoted.text) := by
  obtain ⟨base,fs,read,rfl⟩ := h
  refine ⟨base,fs,read,?_⟩
  let name := (token s).operandName.unquoted.text
  have single : name.splitOn "." = [name] :=
    (Text.splitOn_one _ '.').mpr ⟨rfl,undotted base⟩
  have fields := splitFields read name (·.operandName.unquoted.text) (fun _ id => undotted id)
  rw [single] at fields
  exact fields

theorem Path.single (h : Path s n t) (one : n.text.splitOn "." = [root]) :
    (token s).operandName.unquoted.text = root ∧ CatalogLabel s ∧ t = advance s := by
  obtain ⟨first,fs,read,parts⟩ := h.split
  rw [parts] at one
  obtain ⟨rfl,rest⟩ := List.cons.inj one
  cases read with
  | stop => exact ⟨rfl,first,rfl⟩
  | cons => simp at rest

theorem Path.pair (h : Path s n t) (two : n.text.splitOn "." = [root,field]) :
    (token s).operandName.unquoted.text = root ∧ CatalogLabel s ∧ (token (advance s)).text = "." ∧
      (token (advance (advance s))).operandName.unquoted.text = field ∧ CatalogLabel (advance (advance s)) ∧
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
