-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import ViveProofs.Grammar.Identifier
import ViveProofs.Parser.Arguments.Fill
import ViveProofs.Parser.Operands.Groups
import ViveProofs.Parser.Operands.Reader
import ViveProofs.Parser.Suffix

/-! Parenthesized words and physical call windows. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

theorem Ended.step (h : Ended (input s)) (more : (token s).text ≠ "<eof>") :
    Ended (input (advance s)) := by
  rw [input_advance]
  obtain ⟨last,seen,eof⟩ := h
  cases eq : input s with
  | nil => simp [eq] at seen
  | cons x xs =>
    rw [eq, List.mem_cons] at seen
    rcases seen with rfl | mem
    · rw [head eq] at more
      contradiction
    · exact ⟨last,mem,eof⟩

theorem Word.ended (w : Word stops s x t) (h : Ended (input s)) : Ended (input t) := by
  obtain ⟨xs,next,_,eq,valid,_,rfl⟩ := w
  obtain ⟨last,seen,eof⟩ := h
  rw [eq, List.mem_append] at seen
  rw [input_forward, eq, List.drop_left]
  exact ⟨last,seen.resolve_left (fun m => valid.2.1.no_eof last m eof),eof⟩

abbrev Words := Arguments id (Operand [",",")"]) .list

theorem arguments_segment_iff : Reads Frame.parseArguments s xs t ↔ Words s xs t := by
  rw [Frame.parseArguments,operands_iff]
  exact Arguments.congr (fun _ _ _ => operand_iff)

/-- The plain operation grammar replaces each scalar argument read by
    the compound-word rule, including inside nested groups. -/
theorem arguments_iff (ended : Ended (input s)) :
    Reads Frame.parseArguments s xs t ↔ Arguments id (Word [",",")"]) .list s xs t := by
  rw [Frame.parseArguments, operands_iff]
  constructor
  · intro read
    have move (a : Cursor) (x : String) (b : Cursor) (valid : Ended (input a))
        (piece : Reads (Frame.parseWord [",",")"]) a x b) :
        Word [",",")"] a x b ∧ Ended (input b) := by
      have word := (word_iff valid).mp piece
      exact ⟨word,word.ended valid⟩
    exact (read.transfer (inv := fun a => Ended (input a)) ended (fun _ => Ended.step) move).1
  · intro grammar
    exact grammar.map (fun _ _ _ => Word.reads)

theorem arguments_progress (h : Reads Frame.parseArguments s xs t) : Span s t ∧ s.pos < t.pos :=
  ((operands_iff id _).mp h).progress (fun _ _ _ h => (progress h).1)

/-- The first index and each component of the preceding path retain
    the site of the first token of the operand. -/
def residentBase (scope : Cursor) (site : Site) (root : String) (i : Expr) : Expr :=
  let parts := root.splitOn "."
  let path := parts.tail.foldl (fun e n => Expr.field e (site.token n)) (scope.placeExpr (site.token parts.head!))
  .index path site i

/-- A resident continues through logical postfix selectors. A window
    ends after its offset and count. -/
inductive Place (name : Relation String) (expr : ExprRule) : Relation Frame.CallOperand
  | place (root : name s n u) (plain : (token u).text ≠ "[") : Place name expr s (.place n) u
  | whole (root : name s n u) (left : (token u).text = "[") (dots : whole true (advance u)) :
      Place name expr s (.window n (.literal (token (advance u)) 0)
        (.name (token (advance u))))
        (advance (advance (advance u)))
  | counted (root : name s n u) (left : (token u).text = "[") (dots : leadingDots true (advance u))
      (written : (token (advance (advance u))).text ≠ "]")
      (count : expr 1 (advance (advance u)) len v) (right : (token v).text = "]") :
      Place name expr s (.window n (.literal (token (advance u)) 0) len) (advance v)
  | tail (root : name s n u) (left : (token u).text = "[") (explicit : leadingDots true (advance u) = false)
      (offset : expr 1 (advance u) i v) (dots : whole true v) :
      Place name expr s (.window n i (.windowEnd (token v) (.name (token v)))) (advance (advance v))
  | interval (root : name s n u) (left : (token u).text = "[") (explicit : leadingDots true (advance u) = false)
      (offset : expr 1 (advance u) i v) (dots : leadingDots true v) (written : (token (advance v)).text ≠ "]")
      (stop : expr 1 (advance v) hi w) (right : (token w).text = "]") :
      Place name expr s (.window n i (.windowEnd (token v) hi)) (advance w)
  | resident (root : name s n u) (left : (token u).text = "[") (explicit : leadingDots true (advance u) = false)
      (index : expr 1 (advance u) i v) (right : (token v).text = "]")
      (suffix : Suffix true expr (residentBase (advance v) (token s).toSite n i) (advance v) arg t) :
      Place name expr s (.resident arg) t
  | window (root : name s n u) (left : (token u).text = "[") (explicit : leadingDots true (advance u) = false)
      (offset : expr 1 (advance u) i v) (comma : (token v).text = ",")
      (count : expr 1 (advance v) len w) (right : (token w).text = "]") :
      Place name expr s (.window n i len) (advance w)

def Computed (expr : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  let group := (token s).text == ".." && Frame.placeName (token s 1).text
  s.logicalFrame ∧ (token s 1).text ∉ [",",")"] ∧
    (if group then CallActual true expr 1 s e t else expr 1 s e t) ∧
    (token t).text ∈ [",",")"] ∧
    (Frame.compoundOperand e || (Frame.operandRange? e matches some (.fields ..)))

def Call (name : Relation String) (expr : ExprRule) (s : Cursor) (x : Frame.CallOperand) (t : Cursor) :=
  (∃ e, Computed expr s e t ∧ x = .resident e) ∨
  (¬(∃ e u, Computed expr s e u) ∧ Place name expr s x t)

abbrev CallRule := Call (Operand ["[",",",")"]) ReadExpr

variable {read : List String → Parse String} {rule : Relation String}

def ReadsRoot (read : List String → Parse String) (rule : Relation String) :=
  ∀ {s n t}, Reads (read ["[",",",")"]) s n t ↔ rule s n t

private theorem place_using (root : ReadsRoot read rule) :
    Reads (Frame.parsePlaceOperand read) s x t ↔ Place rule ReadExpr s x t := by
  unfold ReadsRoot at root
  unfold Frame.parsePlaceOperand
  simp only [reads_bind, accept_bind, ↓prefix_bind, reads_get, reads_peek, reads_expect, reads_pure, reads_take, reads_ite]
  simp [root,and_assoc, exists_and_left]
  constructor
  · rintro ⟨a,u,name,(⟨plain,rfl,rfl⟩ | ⟨left,whole | ⟨form,i,v,e,tail⟩⟩)⟩
    · exact .place name plain
    · rcases whole with ⟨dots,_,_,⟨stop,rfl,rfl⟩ | ⟨written,count⟩,right,rfl,rfl⟩
      · exact .whole name left ⟨dots,stop⟩
      · exact .counted name left dots written count right
    · rcases tail with ⟨_,rest⟩ | ⟨right,path,h,rfl⟩
      · rcases rest with ⟨dots,_,_,⟨stop,rfl,rfl⟩ | ⟨written,last⟩,right,rfl,rfl⟩ | ⟨_,comma,_,_,count,right,rfl,rfl⟩
        · exact .tail name left form e ⟨dots,stop⟩
        · exact .interval name left form e dots written last right
        · exact .window name left form e comma count right
      · exact .resident name left form e right (postfix_iff.mp h)
  · intro h
    cases h with
    | place name plain => exact ⟨_,_,name,.inl ⟨plain,rfl,rfl⟩⟩
    | whole name left dots => exact ⟨_,_,name,.inr ⟨left,.inl ⟨dots.1,_,_,.inl ⟨dots.2,rfl,rfl⟩,dots.2,rfl,rfl⟩⟩⟩
    | counted name left dots written count right =>
      exact ⟨_,_,name,.inr ⟨left,.inl ⟨dots,_,_,.inr ⟨written,count⟩,right,rfl,rfl⟩⟩⟩
    | resident name left form i right suffix =>
      exact ⟨_,_,name,.inr ⟨left,.inr ⟨form,_,_,i,.inr ⟨right,_,postfix_iff.mpr suffix,rfl⟩⟩⟩⟩
    | tail name left form offset dots =>
      have sep := dots.1
      simp only [leadingDots,Bool.true_and,beq_iff_eq] at sep
      exact ⟨_,_,name,.inr ⟨left,.inr ⟨form,_,_,offset,.inl ⟨by simp [sep],
        .inl ⟨dots.1,_,_,.inl ⟨dots.2,rfl,rfl⟩,dots.2,rfl,rfl⟩⟩⟩⟩⟩
    | interval name left form offset dots written stop right =>
      have sep := dots
      simp only [leadingDots,Bool.true_and,beq_iff_eq] at sep
      exact ⟨_,_,name,.inr ⟨left,.inr ⟨form,_,_,offset,.inl ⟨by simp [sep],
        .inl ⟨dots,_,_,.inr ⟨written,stop⟩,right,rfl,rfl⟩⟩⟩⟩⟩
    | window name left form offset comma count right =>
      exact ⟨_,_,name,.inr ⟨left,.inr ⟨form,_,_,offset,.inl ⟨by simp [comma],
        .inr ⟨by simp [leadingDots,comma],comma,_,_,count,right,rfl,rfl⟩⟩⟩⟩⟩

private theorem computed_iff :
    Reads Frame.computedOperand? s (some e) t ↔ Computed ReadExpr s e t := by
  simp [Frame.computedOperand?,Computed,reads_ite,and_assoc,argument_iff,ReadExpr]; grind

theorem call_using (root : ReadsRoot read rule) :
    Reads (Frame.parseCallOperand read) s x t ↔ Call rule ReadExpr s x t := by
  simp only [Call,← computed_iff,← place_using root]
  unfold Reads Frame.parseCallOperand
  cases Frame.computedOperand? s with
  | error _ _ => simp
  | ok opt next => cases opt <;> simp <;> grind

theorem call_iff : Reads Frame.parseCallOperand s x t ↔ CallRule s x t :=
  call_using operand_iff

/-- A mode token is separate from the operand only before an identifier.
    In particular, a bare place can still be named `edit`, `move` or `take`. -/
def Marked (rule : Relation String) (s : Cursor) (x : Option Token × Frame.CallOperand) (t : Cursor) :=
  if s.separatedMode s.pos then Call rule ReadExpr (advance (advance s)) x.2 t ∧ some (token s) = x.1 else
  let marked := (token s).text ∈ ["edit","move","take"] ∧
    (Grammar.Lexical.Name (token s 1).text false ∨ Frame.privateName (token s 1).text)
  (marked ∧ Call rule ReadExpr (advance s) x.2 t ∧ some (token s) = x.1) ∨
    (¬marked ∧ Call rule ReadExpr s x.2 t ∧ none = x.1)

theorem marked_using (root : ReadsRoot read rule) :
    Reads (Frame.parseMarkedOperand read) s x t ↔ Marked rule s x t := by
  cases x
  by_cases gap : s.separatedMode s.pos <;>
    simp [Frame.parseMarkedOperand,Frame.placeName,Marked,gap,reads_ite,reads_discard,Grammar.Lexical.name_iff,
      call_using root,and_assoc,exists_and_left]

abbrev MarkedCall := Marked (Operand ["[",",",")"])

theorem marked_iff : Reads Frame.parseMarkedOperand s x t ↔ MarkedCall s x t :=
  marked_using operand_iff

def Actual (rule : Relation String) (s : Cursor) (x : Frame.FrameActual) (t : Cursor) :=
  if s.logicalFrame && s.hasOperandLabel then
    ∃ key u, OperandLabel s key u ∧ x.label? = some key.1 ∧ Marked rule u (x.mode?,x.value) t
  else x.label? = none ∧ Marked rule s (x.mode?,x.value) t

theorem actual_using (root : ReadsRoot read rule) :
    Reads (Frame.frameActual read) s x t ↔ Actual rule s x t := by
  cases x
  unfold Frame.frameActual Actual
  by_cases logical : s.logicalFrame = true <;> by_cases label : s.hasOperandLabel = true <;>
    simp [logical,label,reads_ite,operandLabel_iff,marked_using root,Prod.exists,and_assoc,exists_and_left]
  · constructor
    · rintro ⟨_,_,_,key,_,_,arg,rfl,rfl,at_⟩; exact ⟨_,_,_,key,at_.symm,arg⟩
    · rintro ⟨_,_,_,key,at_,arg⟩; exact ⟨_,_,_,key,_,_,arg,rfl,rfl,at_.symm⟩
  all_goals
    constructor
    · rintro ⟨_,_,arg,rfl,rfl,at_⟩; exact ⟨at_.symm,arg⟩
    · rintro ⟨at_,arg⟩; exact ⟨_,_,arg,rfl,rfl,at_.symm⟩

/-- Group delimiters carry neither a mode nor an override. A label
    precedes the marked operand at its own source site. -/
theorem calls_using (root : ReadsRoot read rule) :
    Reads (Frame.readCallOperands read) s xs t ↔
      Arguments Frame.FrameActual.place (Actual rule) .list s xs t := by
  rw [Frame.readCallOperands, operands_iff]
  exact Arguments.congr (fun _ _ _ => actual_using root)

theorem calls_iff :
    Reads Frame.parseCallOperands s xs t ↔
      Arguments Frame.FrameActual.place (Actual (Operand ["[",",",")"])) .list s xs t :=
  calls_using operand_iff

theorem Words.span (h : Words s xs t) : Span s t := (arguments_progress (arguments_segment_iff.mpr h)).1

end ViveProofs.Parser.Operands
