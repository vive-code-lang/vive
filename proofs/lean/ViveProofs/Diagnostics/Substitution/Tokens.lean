-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Substitution
import ViveProofs.Grammar.Lexer.Transition
import ViveProofs.Text.Suffix

/-! VC-018. The template scanner works at UTF-8 byte positions.
    Describe each token by the sequence of characters it consumes.
    Only a complete bound symbol or a braced interpolation changes. -/
namespace ViveProofs.Diagnostics.Substitution
open Vive.Surface.Frame.Substitution ViveProofs.Text
open Grammar.Lexer (identifier)

/-- A header separator introduces a name even when a colon follows it. -/
theorem header_input (q : Qualifier) (c : Char) (env : Bindings) (name : String)
    (head : q = .name ∨ q = .gap) (sep : c = '<' ∨ c = ',' ∨ c = ':') :
    (q.after c word).binding? env name label locals remaining source =
      if locals.any (·.workerInputs.contains remaining) then none else env[name]? := by
  unfold Qualifier.after
  rcases head with rfl | rfl <;> rcases sep with rfl | rfl | rfl <;>
    cases e : env[name]? <;> cases bound : locals.any (·.workerInputs.contains remaining) <;>
      simp_all +decide [Qualifier.headerName,Qualifier.binding?]

theorem worker_input (q : Qualifier) (row : Vive.Surface.Frame.LocalRow) (site : remaining ∈ row.workerInputs) :
    q.binding? env name label (some row) remaining source = none := by
  cases e : env[name]? <;> simp [Qualifier.binding?,site,e]

/-- A literal continuation of a hole cannot bind a marked private name. -/
theorem private_suffix (q : Qualifier) (row : Vive.Surface.Frame.LocalRow) (name source : String)
    (attached : q.embedded)
    (hole : source.get (source.prev ⟨source.utf8ByteSize - remaining⟩) = '}')
    (marked : row.keys[name]?.any (fun k => !k.marks.isEmpty)) :
    q.binding? env name label (some row) remaining source = none := by
  cases e : env[name]? <;> simp [Qualifier.binding?,e,attached,hole,marked]

abbrev Chars := List Char

def quoted (q : Char) (cs : Chars) (esc := false) : Chars :=
  match cs with
  | [] => []
  | x :: xs =>
    if x == '\n' then cs
    else if x == q && !esc then [x]
    else x :: quoted q xs (!esc && x == '\\')

structure Segment where
  original : Chars
  value? : Option String := none

def Segment.output (part : Segment) : Chars :=
  match part.value? with
  | none => part.original
  | some value => value.data

def label : Chars → Bool
  | [] => false
  | c::cs =>
    if c == ':' then !(cs.head? == some ':') && !(cs.head? == some '=')
    else if c.isWhitespace then label cs else false

def quotedBinding (q : Qualifier) (env : Bindings) (key : String) (rest : Chars)
    (locals : Option Vive.Surface.Frame.LocalRow) (remaining : Nat) (source : String) (label? : Option Nat := none) :=
  let name := if (locals.bind (·.keys.find? key)).any (·.declared) && !env.contains key then (key.drop 1).dropRight 1 else key
  q.binding? env name (fun _ => label?.any (· == remaining) || label rest) locals remaining source

def holeName (cs : Chars) :=
  if cs.head? == some '`' then '`' :: quoted '`' cs.tail else cs.takeWhile identifier

def token (q : Qualifier) (env : Bindings) (c : Char) (cs : Chars) (locals : Option Vive.Surface.Frame.LocalRow) (source : String)
    (label? : Option Nat := none) : Segment :=
  let name := cs.takeWhile identifier
  if c == '#' || (c == '/' && cs.head? == some '/') then ⟨c::cs,none⟩
  else if c == '"' then ⟨c::quoted c cs,none⟩
  else if c == '`' then
    let word := c::quoted c cs
    ⟨word,quotedBinding q env (String.mk word) (cs.drop (quoted c cs).length) locals (width (c::cs)) source label?⟩
  else if c.isAlpha || c == '_' then
    let key := String.mk (c::name)
    if c == 'b' && Grammar.Lexer.prefixWidth cs != 0 then ⟨c::name,none⟩
    else ⟨c::name,q.binding? env key (fun _ => label?.any (· == width (c::cs)) || label (cs.dropWhile identifier)) locals (width (c::cs)) source⟩
  else if c.isDigit then ⟨c::name,none⟩
  else if c == '{' then
    let name := holeName cs
    if (cs.drop name.length).head? == some '}' then
      match interpolation env (String.mk name) q.embedded with
      | some v => ⟨c::name ++ ['}'],some v⟩
      | none => ⟨c::name,none⟩
    else ⟨c::name,none⟩
  else ⟨[c],none⟩

private theorem quoted_prefix (q : Char) (cs : Chars) (esc := false) : quoted q cs esc <+: cs := by
  induction cs generalizing esc with
  | nil => simp [quoted]
  | cons x xs ih => rw [quoted]; split <;> (try split) <;> simp [ih]

private theorem hole_split (cs : Chars) : holeName cs ++ cs.drop (holeName cs).length = cs := by
  have pre : holeName cs <+: cs := by
    unfold holeName
    split
    · rename_i yes
      obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp (beq_iff_eq.mp yes)
      obtain ⟨xs,eq⟩ := quoted_prefix '`' rest
      exact ⟨xs,congrArg (List.cons '`') eq⟩
    · exact ⟨_,List.takeWhile_append_dropWhile ..⟩
  obtain ⟨rest,eq⟩ := pre
  have after_ := congrArg (List.drop (holeName cs).length) eq
  rw [List.drop_left] at after_
  rw [←after_,eq]

theorem consumes (q : Qualifier) (env : Bindings) (c : Char) (cs : Chars) :
    (token q env c cs locals source label?).original ≠ [] ∧ (token q env c cs locals source label?).original <+: (c::cs) := by
  have word : cs.takeWhile identifier <+: cs := ⟨_,List.takeWhile_append_dropWhile ..⟩
  have hole : holeName cs <+: cs := ⟨_,hole_split cs⟩
  have close (h : (cs.drop (holeName cs).length).head? = some '}') : holeName cs ++ ['}'] <+: cs := by
    obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp h
    exact ⟨rest, by simpa [eq] using hole_split cs⟩
  simp only [token]
  repeat' first | split | solve | simp [word,hole,quoted_prefix] | simp_all

theorem interpolation_keys (hit : interpolation env name embedded = some word) :
    ∃ cell, (env[name]? = some cell ∨ env["{" ++ name ++ "}"]? = some cell ∨ env["`" ++ name ++ "`"]? = some cell) ∧
      Vive.Surface.Frame.Substitution.spelling embedded cell = word := by
  unfold interpolation at hit
  obtain ⟨cell,found,rfl⟩ := Option.map_eq_some.mp hit
  refine ⟨cell,?_,rfl⟩
  cases key : env["{" ++ name ++ "}"]? with
  | some v => right; left; simpa [key] using found
  | none =>
    cases plain : env[name]? with
    | some v => left; simpa [key,Vive.Surface.Frame.Family.explicit?,plain] using found
    | none => right; right; simpa [key,Vive.Surface.Frame.Family.explicit?,plain] using found

theorem protected_literal (locals : Option Vive.Surface.Frame.LocalRow)
    (literal : (locals.bind (·.keys.find? key)).any (·.declared) = false) (absent : env[key]? = none) :
    quotedBinding q env key rest locals remaining source = none := by
  simp [quotedBinding, literal, Qualifier.binding?, absent]

theorem quoted_keys (hit : quotedBinding q env key rest locals remaining source label? = some v) :
    env[key]? = some v ∨ env[(key.drop 1).dropRight 1]? = some v := by
  unfold quotedBinding at hit
  split at hit
  · exact .inr (Option.filter_eq_some.mp hit).1
  · exact .inl (Option.filter_eq_some.mp hit).1

/-- Bare and quoted names keep their typed cell. Braced names use its spelling. -/
inductive Replaced (env : Bindings) : Chars → String → Prop
  | bare (key : String) (hit : env[key]? = some v) : Replaced env key.data v
  | quoted (cs : Chars) (q : Qualifier) (hit : quotedBinding q env (String.mk ('`'::cs)) rest locals remaining source label? = some v) :
      Replaced env ('`'::cs) v
  | braced (key : String) (hit : interpolation env key embedded = some v) :
      Replaced env ('{'::key.data ++ ['}']) v

theorem symbol (q : Qualifier) (env : Bindings) (c : Char) (cs : Chars) (matched : (token q env c cs locals source label?).value? = some v) :
    Replaced env (token q env c cs locals source label?).original v := by
  simp only [token] at *
  repeat' first | split | simp_all only [ite_true,ite_false,Bool.false_eq_true,reduceCtorEq,Option.some.injEq]
  · have opening : c = '`' := by simp_all
    subst c
    exact .quoted _ q matched
  · exact .bare _ (Option.filter_eq_some.mp matched).1
  · have opening : c = '{' := by simp_all
    subst c
    exact .braced _ (by assumption)

theorem word (h : Suffix s i (c::cs)) :
    nameAfter s ⟨i⟩ = ⟨i+c.utf8Size + width (cs.takeWhile identifier)⟩ := by
  let j : Vive.Surface.Lexer.Offset i := ⟨(s.next ⟨i⟩).byteIdx,s.lt_next _⟩
  apply String.Pos.ext
  change (Vive.Surface.Lexer.nameEnd s j).val = _
  rw [(Grammar.Lexer.nameEnd_longest j h.next_tail).2,show j.val = _ from h.next]

open Vive.Surface.Lexer Grammar.Lexer in
private theorem quote_stop (q : Quote mark) (i : Offset start) (h : Suffix s i.val cs) (col : Nat) (esc : Bool) :
    ((quoteEnd s (ascii mark) i col esc).map fun x => x.1.val).getD s.utf8ByteSize =
      i.val + width (quoted mark cs esc) := by
  induction cs generalizing i col esc with
  | nil => rw [quoteEnd,dif_neg (by simp [h.empty])]; simp [quoted,h.empty]
  | cons c cs ih =>
    rw [quoteEnd,dif_pos h.inside,h.getByte,quoted]
    simp only [lead_beq _ q.ascii,lead_beq '\n' (by decide),lead_beq '\\' (by decide)]
    split
    · simp [h.size]
    split
    · simp [Offset.next,h.next]
    · rw [ih (i.next s) h.next_tail]
      simp [Offset.next,h.next,Nat.add_assoc]

theorem quote (q : Grammar.Lexer.Quote c) (h : Suffix s i (c::cs)) :
    quotedEnd s c ⟨i⟩ = ⟨i + (c.utf8Size + width (quoted c cs))⟩ := by
  have ok := quote_stop q (Vive.Surface.Lexer.Offset.first i) (h.forward q.ascii) 0 false
  unfold quotedEnd
  split <;> simp_all [Vive.Surface.Lexer.Offset.first,String.endPos,q.ascii.size,Nat.add_assoc]

private theorem last (xs : List Char) (i : Nat) :
    String.utf8GetAux xs ⟨i⟩ ⟨i + width xs⟩ = default := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have ne : i ≠ i + width (x::xs) := by have := width_pos (xs := x::xs) (by simp); omega
    rw [String.utf8GetAux,if_neg (fun h => ne (String.Pos.mk.inj h)),shift_pos,width_cons,←Nat.add_assoc,ih]

private theorem isChar (h : Suffix s i cs) (x : Char) (ok : x ≠ default) :
    (s.get ⟨i⟩ == x) = (cs.head? == some x) := by
  cases cs with
  | nil =>
    obtain ⟨xs,rfl,rfl⟩ := h
    simp only [List.append_nil]
    have peek : (String.mk xs).get ⟨width xs⟩ = default := by
      change String.utf8GetAux _ ⟨0⟩ _ = _
      simpa using last xs 0
    simp [peek]; exact Ne.symm ok
  | cons c cs => rw [h.char]; rfl

private theorem hole_end (h : Suffix s i (c::cs)) : holeEnd s ⟨i⟩ = ⟨i+c.utf8Size + width (holeName cs)⟩ := by
  simp only [holeEnd,show s.next ⟨i⟩ = ⟨i+c.utf8Size⟩ from String.Pos.ext h.next,isChar h.tail '`' (by decide),holeName]
  split
  · rename_i yes
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp (beq_iff_eq.mp yes)
    simpa using quote (.inr rfl) h.tail
  · exact word h

private theorem label_eq (h : Suffix s i cs) : labelAt s ⟨i⟩ = label cs := by
  induction cs generalizing i with
  | nil => rw [labelAt,dif_neg (by simp [h.empty])]; rfl
  | cons c cs ih =>
    rw [labelAt,dif_pos h.inside,h.char]
    have next : s.next ⟨i⟩ = ⟨i + c.utf8Size⟩ := String.Pos.ext h.next
    simp only [next,isChar h.tail ':' (by decide),isChar h.tail '=' (by decide),ih h.tail,label]

def Segment.atByte (t : Segment) (i : Nat) : Step :=
  ⟨⟨i + width t.original⟩,t.value?.map (fun value => (t.original.length,value))⟩

/-- The actual UTF-8 scanner consumes precisely the model token and
    returns its character width and optional binding. -/
theorem step_eq (q : Qualifier) (env : Bindings) (input : Suffix s i (c::cs)) :
    step s env ⟨i⟩ q locals label? = (token q env c cs locals s label?).atByte i := by
  let j := i + c.utf8Size
  let name := cs.takeWhile identifier
  let more := cs.dropWhile identifier
  have tail : Suffix s j cs := input.tail
  have cut : cs = name ++ more := (List.takeWhile_append_dropWhile ..).symm
  have part : Suffix s j (name ++ more) := by rwa [cut] at tail
  have withC : Suffix s i ((c::name) ++ more) := by simpa only [List.cons_append,←cut]
  have next : s.next ⟨i⟩ = ⟨j⟩ := String.Pos.ext input.next
  have endName : nameAfter s ⟨i⟩ = ⟨j + width name⟩ := word input
  have full : s.extract ⟨i⟩ ⟨j + width name⟩ = String.mk (c::name) := by
    simpa [j,Nat.add_assoc] using withC.extract
  have close := isChar part.advance '}' (by decide)
  have remaining : s.utf8ByteSize - i = width (c::cs) := by have := input.size; omega
  simp only [step,token,remaining,input.char,next,isChar tail '/' (by decide),endName,part.extract,full,close,
    label_eq part.advance]
  split
  · simp [Segment.atByte,String.endPos,input.size]
  split
  · rename_i mark
    simp [Segment.atByte,quote (.inl (beq_iff_eq.mp mark)) input,j,Nat.add_assoc]
  by_cases qt : (c == '`') = true
  · obtain ⟨rest,eq⟩ := quoted_prefix c cs
    have text : Suffix s i ((c::quoted c cs) ++ rest) := by simpa [eq]
    have spelled : s.extract ⟨i⟩ ⟨i + (c.utf8Size + width (quoted c cs))⟩ = String.mk (c::quoted c cs) :=
      by simpa using text.extract
    have after_ : cs.drop (quoted c cs).length = rest := by
      have cut_ := congrArg (List.drop (quoted c cs).length) eq.symm
      simpa using cut_
    have next_ := label_eq text.advance
    simp only [width_cons] at next_
    have noBytes : Vive.Surface.Lexer.bytePrefix s i (Vive.Surface.Lexer.ascii c) = 0 := by rw [beq_iff_eq.mp qt]; rfl
    simp [noBytes,Segment.atByte,quote (.inr (beq_iff_eq.mp qt)) input,j,Nat.add_assoc,spelled,qt,quotedBinding,Text.inside_eq,after_,next_]
  simp only [Bool.eq_false_iff.mpr qt,Bool.false_or,Bool.false_and,Bool.not_false,Bool.true_and,Bool.false_eq_true,
    ite_false,part.extract,full,label_eq part.advance]
  split
  · rename_i start
    have ascii := Grammar.Lexer.initial_ascii ((Grammar.Lexical.initial_iff _).mp start)
    simp only [← ascii.lead,bne_iff_ne,ne_eq,Grammar.Lexer.bytePrefix_zero input,
      Bool.and_eq_true,beq_iff_eq,Decidable.not_not]
    dsimp only [name,more] at *
    split <;> simp [Segment.atByte,j,Nat.add_assoc]
  split
  · simp [Segment.atByte,j,name,Nat.add_assoc]
  split
  · have holePart : Suffix s j (holeName cs ++ cs.drop (holeName cs).length) := by rw [hole_split]; exact tail
    simp only [show holeEnd s ⟨i⟩ = ⟨j + width (holeName cs)⟩ from hole_end input,holePart.extract,isChar holePart.advance '}' (by decide)]
    split
    · rename_i yes
      cases interpolation env (String.mk (holeName cs)) q.embedded <;>
        simp [Segment.atByte,j,Nat.add_assoc]
      have yes' := beq_iff_eq.mp yes
      obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp yes'
      have next := holePart.advance
      rw [eq] at next
      apply String.Pos.ext
      simpa [j,Nat.add_assoc] using next.next
    · simp [Segment.atByte,j,Nat.add_assoc]
  · simp [Segment.atByte,j]

end ViveProofs.Diagnostics.Substitution
