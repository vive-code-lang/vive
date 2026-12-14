-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import ViveProofs.Grammar.Identifier
import ViveProofs.Parser.Arguments.Fill
import ViveProofs.Parser.Headers.Selection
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

/-- The first subscript and each component of the preceding path retain
    the site of the first token of the operand. -/
def residentBase (scope : Cursor) (site : Site) (root : String) (part : Subscript) : Expr :=
  let parts := root.splitOn "."
  let path := parts.tail.foldl (fun e n => selectedField scope.values? e (site.token n)) (scope.placeExpr (site.token parts.head!))
  match part with
  | .index i => .index path site i
  | .window i len => .window (selectedParent scope.values? path site .window) site i len

/-- Physical windows and resident reads use the same subscripts as expressions. -/
inductive Place (name : Relation String) (expr : ExprRule) : Relation Frame.CallOperand
  | place (root : name s n u) (plain : (token u).text ≠ "[") :
      Place name expr s (Frame.selectedInput u.values? (token s).toSite n) u
  | window (root : name s n u) (left : (token u).text = "[")
      (part : Bracket expr (advance u) (.window i len) v) (last : (token v).text ∉ [".","["]) :
      Place name expr s (Frame.selectedInput v.values? (token s).toSite n (some (i,len))) v
  | projected (root : name s n u) (left : (token u).text = "[")
      (part : Bracket expr (advance u) (.window i len) v) (more : (token v).text ∈ [".","["])
      (suffix : Suffix expr (residentBase v (token s).toSite n (.window i len)) v arg t) :
      Place name expr s (.resident arg) t
  | resident (root : name s n u) (left : (token u).text = "[")
      (part : Bracket expr (advance u) (.index i) v)
      (suffix : Suffix expr (residentBase v (token s).toSite n (.index i)) v arg t) :
      Place name expr s (.resident arg) t

def Computed (keep : Expr → Bool) (expr : ExprRule) (s : Cursor) (e : Expr) (t : Cursor) :=
  let group := (token s).text == ".."
  ((token s 1).text ∉ [",",")","=>"] ∨ booleanWord (token s).text ∨
    s.fieldNames.contains (token s).unquoted.text) ∧
    (token s).text ≠ "%" ∧ (token s).text ≠ "@" ∧
    (if group then CallActual expr 1 s e t else expr 1 s e t) ∧
    (token t).text ∈ [",",")"] ∧
    (Frame.compoundOperand e || (Frame.operandRange? e matches some (.fields ..)) || keep e)

def Call (keep : Expr → Bool) (name : Relation String) (expr : ExprRule) (s : Cursor) (x : Frame.CallOperand) (t : Cursor) :=
  (∃ e, Computed keep expr s e t ∧ x = .resident e) ∨
  (¬(∃ e u, Computed keep expr s e u) ∧ Place name expr s x t)

abbrev CallRule := Call (fun _ => false) (Operand [",",")","[","=>"]) ReadExpr

variable {keep : Expr → Bool} {read : List String → Parse String} {rule : Relation String}

def ReadsRoot (read : List String → Parse String) (rule : Relation String) :=
  ∀ {s n t}, Reads (read [",",")","[","=>"]) s n t ↔ rule s n t

private theorem place_using (root : ReadsRoot read rule) :
    Reads (Frame.parsePlaceOperand read) s x t ↔ Place rule ReadExpr s x t := by
  unfold ReadsRoot at root
  unfold Frame.parsePlaceOperand
  simp only [reads_bind,accept_bind,reads_get,reads_peek,bracket_iff,reads_pure,reads_ite]
  simp [root,and_assoc,exists_and_left]

  constructor
  · rintro ⟨_,_,name,⟨plain,rfl,rfl⟩ | ⟨left,sub,_,part,rest⟩⟩
    · exact .place name plain
    cases sub with
    | window i len =>
      simp [reads_ite,and_assoc,exists_and_left,postfix_iff] at rest
      rcases rest with ⟨more,_,tail,rfl⟩ | ⟨dot,index,rfl,rfl⟩
      · exact .projected name left part (by simpa using more) tail
      · exact .window name left part (by simp [dot,index])
    | index i =>
      simp [and_assoc,exists_and_left,postfix_iff] at rest
      obtain ⟨_,tail,rfl⟩ := rest
      exact .resident name left part tail
  · intro h
    cases h with
    | place name plain => exact ⟨_,_,name,.inl ⟨plain,rfl,rfl⟩⟩
    | window name left part last =>
      refine ⟨_,_,name,.inr ⟨left,_,_,part,?_⟩⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at last
      simp [last,and_assoc,exists_and_left]
    | projected name left part more tail =>
      refine ⟨_,_,name,.inr ⟨left,_,_,part,?_⟩⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at more
      simpa [more,and_assoc,exists_and_left,postfix_iff,residentBase,Subscript.select] using tail
    | resident name left part tail =>
      refine ⟨_,_,name,.inr ⟨left,_,_,part,?_⟩⟩
      simpa [and_assoc,exists_and_left,postfix_iff,residentBase,Subscript.select] using tail

private theorem computed_iff :
    Reads (Frame.computedOperand? keep) s (some e) t ↔ Computed keep ReadExpr s e t := by
  have member (key : String) : (!s.fieldNames.isEmpty && s.fieldNames.contains key) =
      s.fieldNames.contains key := by
    cases e : s.fieldNames.isEmpty <;> simp [Std.HashMap.contains_of_isEmpty,e]
  simp [Frame.computedOperand?,member,Computed,reads_ite,and_assoc,argument_iff,ReadExpr]; grind

theorem call_using (root : ReadsRoot read rule) :
    Reads (Frame.parseCallOperand read keep) s x t ↔ Call keep rule ReadExpr s x t := by
  simp only [Call,← computed_iff,← place_using root]
  unfold Reads Frame.parseCallOperand
  cases Frame.computedOperand? keep s with
  | error _ _ => simp
  | ok opt next => cases opt <;> simp <;> grind

theorem call_iff : Reads Frame.parseCallOperand s x t ↔ CallRule s x t :=
  call_using operand_iff

/-- A mode token is separate from the operand only before an identifier.
    In particular, a bare place can still be named `edit`, `move` or `take`. -/
def Marked (keep : Expr → Bool) (rule : Relation String) (s : Cursor) (x : Option Token × Frame.CallOperand) (t : Cursor) :=
  let marked := (token s).text ∈ ["edit","move","take"] ∧
    transferOperand (token s 1).text = true
  (marked ∧ Call keep rule ReadExpr (advance s) x.2 t ∧ some (token s) = x.1) ∨
    (¬marked ∧ Call keep rule ReadExpr s x.2 t ∧ none = x.1)

theorem marked_using (root : ReadsRoot read rule) :
    Reads (Frame.parseMarkedOperand read keep) s x t ↔ Marked keep rule s x t := by
  cases x
  simp [Frame.parseMarkedOperand,Marked,reads_ite,call_using root,and_assoc,exists_and_left]
  rfl

abbrev MarkedCall := Marked (fun _ => false) (Operand [",",")","[","=>"])

theorem marked_iff : Reads Frame.parseMarkedOperand s x t ↔ MarkedCall s x t :=
  marked_using operand_iff

/-- An arrow accepts one ordinary input and a named destination.
    In its absence the reader leaves the next token in place. -/
def Writeback (mode : Option Token) (value : Frame.CallOperand) (s : Cursor)
    (dst : Option Token) (t : Cursor) :=
  ((token s).text ≠ "=>" ∧ none = dst ∧ s = t) ∨
  ((token s).text = "=>" ∧ mode = none ∧ ∃ n key u path,
    value = .place n ∧ n ≠ ".." ∧ Vive.Source.hasMarker n '%' = false ∧
    Vive.Source.hasMarker n '@' = false ∧ Headers.PlaceToken (advance s) key u ∧
    (∃ fields, CatalogFields u fields t ∧ fields.foldl qualify key.text = path) ∧
    some {key with text := Frame.selectedPath t.values? path} = dst)

theorem writeback_iff : Reads (Frame.parseWriteback mode value) s dst t ↔ Writeback mode value s dst t := by
  cases value <;>
    simp [Frame.parseWriteback,Writeback,accept_bind,reads_ite,Headers.placeToken_iff,qualifiedFields,and_assoc,exists_and_left]
  simp [and_left_comm]

def Actual (keep : Expr → Bool) (rule : Relation String) (s : Cursor) (x : Frame.FrameActual) (t : Cursor) :=
  let located := fun (u : Cursor) =>
    x.origin? = u.tokens[u.pos+x.mode?.isSome.toNat]? ∧ (token u).text ≠ "=>" ∧
      ∃ v, Marked keep rule u (x.mode?,x.value) v ∧ Writeback x.mode? x.value v x.writeback? t
  if s.hasOperandLabel then
    ∃ key u, OperandLabel s key u ∧ x.label? = some key.1 ∧ located u
  else x.label? = none ∧ located s

theorem actual_using (root : ReadsRoot read rule) :
    Reads (Frame.frameActual read keep) s x t ↔ Actual keep rule s x t := by
  cases x
  unfold Frame.frameActual Actual
  by_cases label : s.hasOperandLabel = true <;>
    simp [label,reads_ite,operandLabel_iff,marked_using root,
      writeback_iff,Prod.exists,and_assoc,exists_and_left]
  · constructor
    · rintro ⟨_,_,_,key,word,_,_,_,arg,_,dst,rfl,rfl,at_,src,rfl⟩
      exact ⟨_,_,_,key,at_.symm,src.symm,word,_,arg,dst⟩
    · rintro ⟨_,_,_,key,at_,src,word,_,arg,dst⟩
      exact ⟨_,_,_,key,word,_,_,_,arg,_,dst,rfl,rfl,at_.symm,src.symm,rfl⟩
  · constructor
    · rintro ⟨word,_,_,_,arg,_,dst,rfl,rfl,at_,src,rfl⟩
      exact ⟨at_.symm,src.symm,word,_,arg,dst⟩
    · rintro ⟨at_,src,word,_,arg,dst⟩
      exact ⟨word,_,_,_,arg,_,dst,rfl,rfl,at_.symm,src.symm,rfl⟩

/-- Group delimiters carry neither a mode nor an override. A label
    precedes the marked operand at its own source site. -/
theorem calls_using (root : ReadsRoot read rule) :
    Reads (Frame.readCallOperands read keep) s xs t ↔
      Arguments Frame.FrameActual.place (Actual keep rule) .list s xs t := by
  rw [Frame.readCallOperands, operands_iff]
  exact Arguments.congr (fun _ _ _ => actual_using root)

theorem calls_iff :
    Reads Frame.parseCallOperands s xs t ↔
      Arguments Frame.FrameActual.place (Actual (fun _ => false) (Operand [",",")","[","=>"])) .list s xs t :=
  calls_using operand_iff

theorem Words.span (h : Words s xs t) : Span s t := (arguments_progress (arguments_segment_iff.mpr h)).1

end ViveProofs.Parser.Operands
