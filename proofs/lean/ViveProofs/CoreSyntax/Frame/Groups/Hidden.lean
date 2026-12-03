-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Groups
import ViveProofs.CoreSyntax.Frame.Exit
import ViveProofs.CoreSyntax.Unicode.Sentence

/-! Visibility determines the binding for a field at its first
    occurrence. Hidden bindings cannot be spelled by the physical
    lexer, since a left parenthesis there forms its own token. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame visible hidden)
open Vive.FrameCalls (Proc Slot)
open Vive.Frontend.Layouts (groupNames hiddenName)

private theorem starts (name : String) : ∃ tail, (hiddenName name).toList = '(' :: 'p' :: tail := by
  unfold hiddenName
  simp only [String.toList,String.data_append]
  exact ⟨_,rfl⟩

theorem no_identifier (name : String) : ¬Header.Name (hiddenName name) := by
  intro valid
  have no := valid.excludes (c := '(') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  obtain ⟨_,e⟩ := starts name
  rw [e] at no
  exact no List.mem_cons_self

private theorem no_word {cs : List Char} (h : Unicode.Word {} src (c::cs) rest) : c ≠ '(' := by
  intro eq
  subst c
  cases h with | char no _ => exact no ⟨rfl,.inr ⟨rfl,.inr (.inl rfl)⟩⟩

private theorem excluded (h : Unicode.Sentence chars ws) (form : w.toList = '(' :: 'p' :: tail) : w ∉ ws := by
  induction h with
  | eof | comment => simp
  | gap _ _ ih => exact ih
  | left _ ih | right _ ih =>
    simp only [List.mem_cons,not_or]
    refine ⟨?_,ih⟩
    intro eq
    rw [eq] at form
    cases form
  | word raw _ ih =>
    simp only [List.mem_cons,not_or]
    refine ⟨?_,ih⟩
    intro eq
    rw [eq] at form
    exact no_word raw (List.cons.inj form).1

theorem lexical (h : Unicode.Sentence chars ws) (name : String) : hiddenName name ∉ ws := by
  obtain ⟨tail,form⟩ := starts name
  exact excluded h form

theorem lexical_key (h : Unicode.Sentence chars ws) (mem : w ∈ ws) (name : String) : fieldName w ≠ hiddenName name := by
  intro bad
  obtain ⟨tail,form⟩ := starts name
  have whole := List.takeWhile_append_dropWhile (l := w.toList) (p := (· != ':'))
  change (fieldName w).toList ++ _ = w.toList at whole
  rw [bad,form] at whole
  exact excluded h whole.symm mem

theorem unspellable (source name : String) : hiddenName name ∉ Vive.Source.tokens source :=
  lexical ((Unicode.tokens_iff source).mp rfl) name

def internal (fs : List Frame) (caller : Proc) (s : Slot) :=
  if (output fs caller s).isEmpty then hiddenName s.name else s.name

theorem table (fs : List Frame) (c : Proc) :
    groupNames fs c = c.slots.map (fun slot => (slot.name,internal fs c slot)) := by
  unfold groupNames visible internal output
  simp only [List.map_zip_eq_zipWith,List.zipWith_map_right,List.zipWith_self]
  rfl

theorem writes {c : Proc} (first : First c.slots n slot) : (groupNames fs c).lookup n = some (internal fs c slot) := by
  obtain ⟨rfl,pre,post,eq,no⟩ := first
  rw [table,eq,List.map_append,List.lookup_append]
  have absent : (pre.map (fun s => (s.name,internal fs c s))).lookup slot.name = none := by
    rw [List.lookup_eq_none_iff]
    rintro _ m
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    simpa using Ne.symm (no x mem)
  simp [absent]

theorem disclosed (schemas : Collection ms fs) (frame : f ∈ fs) (field_ : f.fields[i]? = some x)
    (first : First caller.slots x.name (slotAt f i x)) (ok : Allowed caller f x) :
    (groupNames fs caller).lookup x.name = some x.name := by
  rw [writes first,internal,(spelled schemas frame field_).mpr ok]
  have ne := identifier_nonempty ((schemas.ready frame).fields _ (List.mem_of_getElem? field_))
  have full := (Text.filled x.name).mpr (fun eq => ne (String.ext eq))
  simp [slotAt,full]

theorem inaccessible (schemas : Collection ms fs) (frame : f ∈ fs)
    (first : First caller.slots x.name (slotAt f i x)) (denied : ¬Allowed caller f x) :
    (groupNames fs caller).lookup x.name = some (hiddenName x.name) := by
  rw [writes first,internal,output]
  cases h : hidden fs caller (slotAt f i x)
  · exact False.elim (denied ((brand schemas frame).mp h))
  · rfl

end ViveProofs.CoreSyntax.Schemas.Groups
