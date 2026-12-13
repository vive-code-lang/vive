-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Application.Trail
import ViveProofs.Grammar.Shapes
import ViveProofs.Parser.Family.Grammar.Private

/-! Project balanced type argument groups from the production lookahead
    to the named EBNF rule, with each shift used as two delimiters. -/
namespace ViveProofs.Parser.Applications
open Vive.Surface
open Grammar.Angles (Mark)

open Grammar (Rule Rules Derives Supplies Vocabulary)
open Grammar.Lexical (vocabulary)
local infixr:60 " ⋅ " => Rule.seq

private def part := Rule.ref "frame-part"
private def word := Rule.ref "frame-word"
private def group := Rule.ref "frame-type-arguments"
private def trailing := Rule.many (.literal "," ⋅ word)
private def emptyCount := Rule.literal "[" ⋅ .literal "]"
private def count := Rule.literal "[" ⋅ word ⋅ trailing ⋅ .literal "]"
private def suffix (started : Bool) := (if started then Rule.many part else word) ⋅ trailing
private def closer (marked : Bool) := if marked then Rule.token "" else Rule.literal ">"
private def angled (marked : Bool) := Rule.literal "<" ⋅ suffix false ⋅ closer marked

/-- The two interpretations differ at the closing angle. Its marked
    version permits a half of a double closer in this role. -/
def argumentShapes (marked : Bool) : Rules := [
  ("frame-word", part ⋅ .many part),
  ("frame-part", .token "INT"), ("frame-part", .token "FLOAT"), ("frame-part", .token "CORE-NAME"),
  ("frame-part", .literal "&"), ("frame-part", emptyCount), ("frame-part", count),
  ("frame-part", group), ("frame-type-arguments", angled marked)] ++
  punctuation.map (fun symbol => ("frame-part",.literal symbol))

structure ArgumentForms (g : Rules) : Prop where
  ordinary : Supplies g (argumentShapes false)
  marked : Supplies (Grammar.Angles.rules g) (argumentShapes true)

def argumentForms (g : Rules) : Except String (PLift (ArgumentForms g)) := do
  let ordinary ← Grammar.supply g (argumentShapes false)
  let marked ← Grammar.supply (Grammar.Angles.rules g) (argumentShapes true)
  return ⟨ordinary.down,marked.down⟩

private def original : Vocabulary Mark where
  literal s m := vocabulary.literal s m.token
  token k m := vocabulary.token k m.token

private def meaning (marked : Bool) := if marked then Grammar.Angles.vocabulary vocabulary else original

private abbrev ReadsAs (g : Rules) (marked : Bool) := Derives g (meaning marked)

private theorem plain (h : ReadsAs g false r ms) : Derives g vocabulary r (ms.map Mark.token) := by
  induction h with
  | literal h => exact .literal h
  | token h => exact .token h
  | ref e _ ih => exact .ref e ih
  | seq _ _ ih ik => simpa using Derives.seq ih ik
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | absent => exact .absent
  | present _ ih => exact .present ih
  | nil => exact .nil
  | more _ _ ih ik => simpa using Derives.more ih ik

private theorem symbol {t : Token} (text : t.text = w) : ReadsAs g marked (.literal w) [.raw t] := by
  apply Derives.literal
  cases marked <;> exact beq_iff_eq.mpr text

private theorem classified {t : Token} (name : k ≠ "") (hit : vocabulary.token k t) :
    ReadsAs g marked (.token k) [.raw t] := by
  apply Derives.token
  cases marked with
  | false => exact hit
  | true => simpa [meaning, Grammar.Angles.vocabulary, name] using hit

private theorem right {c : Mark} (ok : c.token.text = ">") : ReadsAs g marked (closer marked) [c] := by
  cases marked with
  | false => exact Derives.literal (beq_iff_eq.mpr ok)
  | true => exact Derives.token (beq_iff_eq.mpr ok)

private theorem atom (forms : Supplies g (argumentShapes marked)) (d : Data t) :
    ReadsAs g marked part [.raw t] := by
  rcases d with name | num | fl | mark
  · exact forms _ _ (by simp [argumentShapes]) _ (classified (by decide) name)
  · exact forms _ _ (by simp [argumentShapes]) _ (classified (by decide) num)
  · exact forms _ _ (by simp [argumentShapes]) _ (classified (by decide) fl)
  · exact forms "frame-part" (.literal t.text)
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,mark,rfl⟩)) _ (symbol rfl)

private theorem atoms (forms : Supplies g (argumentShapes marked)) (data : ∀ t ∈ ws, Data t) :
    ReadsAs g marked (.many part) (List.map Mark.raw ws) := by
  induction ws with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp data
    exact .more (atom forms head) (ih tail)

private theorem bracketed {right : Token} (forms : Supplies g (argumentShapes marked)) (start : t.text = "[")
    (data : ∀ v ∈ ws, Data v) (finish : right.text = "]") :
    ReadsAs g marked part (.raw t :: List.map Mark.raw ws ++ [.raw right]) := by
  cases ws with
  | nil => exact forms _ emptyCount (by simp [argumentShapes]) _ (.seq (symbol start) (symbol finish))
  | cons v vs =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp data
    have width : ReadsAs g marked word (.raw v :: vs.map Mark.raw) :=
      forms _ _ (by simp [argumentShapes]) _ (.seq (atom forms head) (atoms forms tail))
    have end_ : ReadsAs g marked (trailing ⋅ .literal "]") [.raw right] :=
      .seq (xs := []) .nil (symbol finish)
    have body : ReadsAs g marked count ([.raw t] ++ (.raw v :: vs.map Mark.raw ++ [.raw right])) :=
      .seq (symbol start) (.seq width end_)
    exact forms _ count (by simp [argumentShapes]) _ body

private theorem morePart (forms : Supplies g (argumentShapes marked))
    (p : ReadsAs g marked part xs) (h : ReadsAs g marked (suffix true) ys) :
    ReadsAs g marked (suffix ready) (xs ++ ys) := by
  cases h with
  | seq parts tail =>
    rw [←List.append_assoc]
    cases ready with
    | true => exact .seq (.more p parts) tail
    | false => exact .seq (forms _ _ (by simp [argumentShapes]) _ (.seq p parts)) tail

private theorem moreArgs {t : Token} (comma : t.text = ",") (h : ReadsAs g marked (suffix false) xs) :
    ReadsAs g marked (suffix true) (.raw t :: xs) := by
  cases h with
  | seq w rest => exact .seq (xs := []) .nil (.more (.seq (symbol comma) w) rest)

private theorem wrap (forms : Supplies g (argumentShapes marked)) {t : Token} {c : Mark}
    (first : t.text = "<") (inside : ReadsAs g marked (suffix false) xs) (last : c.token.text = ">") :
    ReadsAs g marked group (.raw t :: xs ++ [c]) := by
  have shape : ReadsAs g marked (angled marked) ([Mark.raw t] ++ (xs ++ [c])) :=
    Derives.seq (symbol first) (Derives.seq inside (right last))
  exact forms _ _ (by simp [argumentShapes]) _ shape

/-- Extract one complete sequence ending at the matching closing mark.
    Nested groups first consume their own matching prefixes. The rest
    continues at a strictly shorter suffix and the parent depth. -/
private theorem extract (forms : Supplies g (argumentShapes marked)) (h : TrailParts (d+1) active ms) :
    ∃ xs c tail, ms = xs ++ c :: tail ∧ ReadsAs g marked (suffix active) xs ∧
      c.token.text = ">" ∧ TrailParts d true tail := by
  cases h with
  | close last next => exact ⟨[],_,_,rfl,.seq (xs := []) .nil .nil,last,next⟩
  | borrow amp next =>
    obtain ⟨xs,_,_,eq,parts,last,rest⟩ := extract forms next
    have piece := forms "frame-part" _ (by simp [argumentShapes]) _ (symbol (marked:=marked) amp)
    exact ⟨.raw _ :: xs,_,_,by rw [eq]; rfl,morePart forms piece parts,last,rest⟩
  | atom piece next =>
    obtain ⟨xs,_,_,eq,parts,last,rest⟩ := extract forms next
    exact ⟨.raw _ :: xs,_,_,by rw [eq]; rfl,morePart forms (atom forms piece) parts,last,rest⟩
  | dimension start data finish next =>
    obtain ⟨xs,_,_,eq,parts,last,rest⟩ := extract forms next
    refine ⟨_,_,_,?_,morePart forms (bracketed forms start data finish) parts,last,rest⟩
    simp [eq,List.append_assoc]
  | comma sep next =>
    obtain ⟨xs,_,_,eq,parts,last,rest⟩ := extract forms next
    exact ⟨.raw _ :: xs,_,_,by rw [eq]; rfl,moreArgs sep parts,last,rest⟩
  | start left next =>
    obtain ⟨inner,m,rem,first,inside,close,more⟩ := extract forms next
    obtain ⟨suffix_,c,tail,second,parts,last,rest⟩ := extract forms more
    have nested := wrap forms left inside close
    have sub := forms "frame-part" group (by simp [argumentShapes]) _ nested
    refine ⟨(.raw _ :: inner ++ [m]) ++ suffix_,c,tail,?_,morePart forms sub parts,last,rest⟩
    simp [first,second,List.append_assoc]
termination_by ms.length
decreasing_by
  all_goals subst_vars; simp <;> omega

private theorem derivation (forms : Supplies g (argumentShapes marked)) {t : Token}
    (start : t.text = "<") (h : TrailParts 1 false ms) : ReadsAs g marked group (.raw t :: ms) := by
  obtain ⟨_,_,_,rfl,inside,last,rest⟩ := extract forms h
  cases rest
  exact wrap forms start inside last

/-- Both the role-aware and the ordinary derivations use the same
    expansion. Every split corresponds to the two closers of nested
    type argument lists. -/
theorem Candidate.grammar (h : Candidate root s stop) (forms : ArgumentForms g)
    (sep : Separated (spellings s.tokens s.pos stop))
    (numbers : Numbers (spellings s.tokens s.pos stop)) :
    Grammar.Angles.Derives g vocabulary (.ref "frame-type-arguments") (spellings s.tokens s.pos stop) := by
  let raw := spellings s.tokens s.pos stop
  refine ⟨marks raw,expanded _,?_⟩
  obtain ⟨t,tail,shape,start,h⟩ := h.trail sep numbers
  rw [show marks raw = .raw t :: tail from shape]
  exact ⟨derivation forms.marked start h,plain (derivation forms.ordinary start h)⟩

theorem Candidate.lexed_grammar (h : Candidate root s stop) (forms : ArgumentForms g)
    (sep : Separated (slice s.tokens s.pos stop)) (source : lex path text line = .ok s.tokens) :
    Grammar.Angles.Derives g vocabulary (.ref "frame-type-arguments") (slice s.tokens s.pos stop) := by
  have same : spellings s.tokens s.pos stop = slice s.tokens s.pos stop := by
    unfold spellings
    have plain : ∀ t ∈ slice s.tokens s.pos stop, t.operandName = id t := by
      intro t mem
      exact operandName_self _ (Family.private_inaccessible
        (Grammar.Lexer.lex_member source (List.mem_of_mem_drop (List.mem_of_mem_take mem))))
    simpa only [List.map_id] using List.map_congr_left plain
  have numbers := (Numbers.located (Grammar.Lexer.lex_located source)).slice (p := s.pos) (stop := stop)
  rw [←same] at sep numbers ⊢
  exact h.grammar forms sep numbers

end ViveProofs.Parser.Applications
