-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Infix
import ViveProofs.Parser.Region
import ViveProofs.Parser.Path
import ViveProofs.Parser.Number
import ViveProofs.Text.Prefix

/-! A logical range names a source, repeats a literal or forwards
    matching places. Labels retain their own token and expression. -/
namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (primary)
open Grammar.Lexical (Integer)

inductive FillLiteral (negative : Bool) (s : Cursor) : Expr → Prop
  | integer (digit : (token s).text.front.isDigit) (plain : (token s).isDecimal = false)
      (num : Integer (token s).text n) : FillLiteral negative s (.literal (token s) n)
  | decimal (dec : (token s).isDecimal) : FillLiteral negative s (.name (token s))
  | boolean (pos : negative = false) (bool : (token s).text = "true" ∨ (token s).text = "false") :
      FillLiteral negative s (.boolean (token s).toSite ((token s).text == "true"))

def projected (s : Cursor) := Vive.Identifier.valid (token s).text && !["true","false"].contains (token s).text

def RangeSource (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  ∃ xs, Fields (advance s) xs t ∧
    xs.foldl Expr.field (s.placeExpr (token s)) = e

theorem rangeSource_iff : Reads Parser.rangeSource s e t ↔ RangeSource s e t := by
  have eq : Parser.rangeSource = (do
      let root ← take
      Pass.Recursion.loop (fieldStep Expr.field) ((← get).placeExpr root)) := by
    unfold Parser.rangeSource fieldStep
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq]
  simp only [reads_bind,reads_take,reads_get,fieldLoop_iff,and_assoc,exists_and_left,exists_eq_left']
  rfl

/-- An attached name after a separate marker starts another group.
    Otherwise the second marker finishes the current range. -/
def Fallback (s : Cursor) : Prop :=
  let marker := token s
  let prev := s.tokens[s.pos-1]!
  marker.text = ".." ∧ ((prev.line = marker.line ∧ marker.column ≤ prev.endColumn) ∨
    ∀ n, s.tokens[s.pos+1]? = some n →
      n.line ≠ marker.line ∨ n.column ≠ marker.endColumn ∨ ¬Vive.Identifier.valid n.text)

theorem fallback_iff (s : Cursor) : Parser.hasFallback s (token s) ↔ Fallback s := by
  simp only [Parser.hasFallback,Fallback]
  cases s.tokens[s.pos+1]? <;> simp [or_assoc]

def ProjectedArgument (gap : Token) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ source u, RangeSource s source u ∧
    ((Fallback u ∧ .binary gap source (.name (token u)) = e ∧ advance u = t) ∨
     (¬Fallback u ∧ .field source gap = e ∧ u = t))

theorem projectedArgument_iff : Reads (Parser.projectedArgument gap) s e t ↔ ProjectedArgument gap s e t := by
  simp only [Parser.projectedArgument, ProjectedArgument, reads_bind, rangeSource_iff, reads_get, reads_peek, reads_ite,
    fallback_iff,
    reads_take, reads_pure, and_assoc, exists_and_left, exists_eq_left', beq_iff_eq, true_and, exists_const]

inductive Remaining (s : Cursor) : Expr → Cursor → Prop
  | bare (close : (token (advance s)).text = ")" ∨ (token (advance s)).text = ",") :
      Remaining s (.name (token s)) (advance s)
  | source (root : projected (advance s)) (path : ProjectedArgument (token s) (advance s) val t) :
      Remaining s val t
  | pos (value : FillLiteral false (advance s) val) :
      Remaining s (.unary (token s) val) (advance (advance s))
  | neg (minus : (token (advance s)).text = "-") (value : FillLiteral true (advance (advance s)) val) :
      Remaining s (.unary (token s) (.unary (token (advance s)) val)) (advance (advance (advance s)))

theorem Remaining.afterHead (h : Remaining s e t) : Span (advance s) t := by
  cases h
  · exact .refl
  · rename_i path
    obtain ⟨_,_,⟨_,links,_⟩,ending⟩ := path
    have span := Span.advance.trans links.span
    rcases ending with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact span.trans .advance
    · exact span
  · exact .advance
  · exact Span.advance.trans .advance

theorem Remaining.span (h : Remaining s e t) : Span s t := Span.advance.trans h.afterHead

private theorem numeric (d : (token s).text.front.isDigit) :
    Reads (primary (token s) true (token s).text) s e t ↔
      (if (token s).isDecimal then e = .name (token s)
       else ∃ n, Integer (token s).text n ∧ e = .literal (token s) n) ∧ t = advance s := by
  have unquoted : Vive.Core.ByteLiterals.quoted (token s).text = false := by
    have mark : (token s).text.front ≠ '"' := fun eq => by rw [eq] at d; contradiction
    have prefix_ : (token s).text.front ≠ 'b' := fun eq => by rw [eq] at d; contradiction
    simp [Vive.Core.ByteLiterals.quoted,Vive.Core.ByteLiterals.binary,mark,prefix_]
  rw [primary] <;> try solve | intro h; rw [h] at d; contradiction
  cases dec : (token s).isDecimal <;>
    simp [d,unquoted,integer_read,eq_comm,and_assoc,exists_and_left] <;> simp [and_comm,and_left_comm,and_assoc]

private def permitted (negative : Bool) (s : Cursor) :=
  (token s).text.front.isDigit || (!negative && ((token s).text == "true" || (token s).text == "false"))

private theorem truth (h : (token s).text = "true" ∨ (token s).text = "false") :
    Reads (primary (token s) true (token s).text) s e t ↔
      e = .boolean (token s).toSite ((token s).text == "true") ∧ t = advance s := by
  rcases h with h | h <;> rw [h,primary] <;> simp [h,eq_comm,and_comm]

private theorem fill_iff : permitted negative s ∧ Reads (primary (token s) true (token s).text) s e t ↔
    FillLiteral negative s e ∧ t = advance s := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · rintro ⟨d | ⟨pos,word⟩,read⟩
    · obtain ⟨value,rfl⟩ := (numeric d).mp read
      split at value
      · subst e; exact ⟨.decimal (by assumption),rfl⟩
      · obtain ⟨_,num,rfl⟩ := value
        exact ⟨.integer d (Bool.eq_false_iff.mpr (by assumption)) num,rfl⟩
    · obtain ⟨rfl,rfl⟩ := (truth word).mp read
      exact ⟨.boolean pos word,rfl⟩
  · rintro ⟨value,rfl⟩
    cases value with
    | integer d plain num => exact ⟨.inl d, (numeric d).mpr ⟨by simp [plain,num],rfl⟩⟩
    | decimal dec =>
      have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp dec).1).1
      exact ⟨.inl d, (numeric d).mpr ⟨by simp [dec],rfl⟩⟩
    | boolean pos word => exact ⟨.inr ⟨pos,word⟩,(truth word).mpr ⟨rfl,rfl⟩⟩

private theorem excludes_source (h : permitted neg s) : ¬ projected s := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with digit | ⟨_,yes|no⟩
  · intro projected_
    have valid := (Bool.and_eq_true_iff.mp projected_).1
    unfold Vive.Identifier.valid at valid
    simp only [Bool.and_eq_true,Grammar.Lexical.initial_iff] at valid
    simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at digit
    exact Grammar.Lexer.digit_not_letter (.inl digit) ((Grammar.Lexer.lead_letter _).mpr valid.1.2)
  · simp [projected,yes]
  · simp [projected,no]

theorem fieldLabel_iff (spelling : Token → Token) : Reads (Parser.fieldLabel spelling) s x t ↔
    Vive.Identifier.valid (spelling (token s)).text ∧ spelling (token s) = x ∧ advance s = t := by
  simp [Parser.fieldLabel,reads_bind,reads_take,reads_ite,reads_pure,reads_syntaxError,and_assoc]

/-- Labels describe the callee. Every component uses field-name
    authority without consulting the caller's visible places. -/
def LabelField (name : String) (s : Cursor) (out : ForInStep String) (t : Cursor) :=
  if (token s).text = "." then
    Vive.Identifier.valid (token (advance s)).text ∧
      advance (advance s) = t ∧ .yield (name ++ "." ++ (token (advance s)).text) = out
  else .done name = out ∧ s = t

private theorem LabelField.span (h : LabelField name s out t) : Span s t := by
  unfold LabelField at h
  split at h
  · rw [← h.2.1]; exact Span.advance.trans .advance
  · rw [← h.2]; exact .refl

private def labelStep (name : String) : Parse (ForInStep String) := do
  if ← accept "." then return .yield (name ++ "." ++ (← Parser.fieldLabel).text)
  return .done name

private theorem labelStep_iff : Reads (labelStep name) s out t ↔ LabelField name s out t := by
  rw [labelStep,accept_bind]
  by_cases dot : (token s).text = "." <;>
    simp [LabelField,reads_bind,fieldLabel_iff,dot,and_assoc,exists_and_left]

private theorem labelFields_iff : Reads (dottedFields Parser.fieldLabel name) s text t ↔
    Steps LabelField name s text t := by
  have eq : dottedFields Parser.fieldLabel name = Pass.Recursion.loop labelStep name := by
    unfold dottedFields labelStep
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,loop_iff]
  exact Steps.congr (fun _ _ _ _ => labelStep_iff)

theorem operandName_self (t : Token) (plain : ¬Vive.Identifier.privateName t.text) :
    t.operandName = t := by
  cases role : t.role <;> simp [Token.operandName,role,plain]

def OperandLabel (s : Cursor) (key : Token × Token) (t : Cursor) :=
  ∃ text u, Vive.Identifier.valid (token s).operandName.text ∧ Steps LabelField (token s).operandName.text (advance s) text u ∧
    (token u).text = ":" ∧ key = ({(token s).operandName with text},token u) ∧ t = advance u

theorem OperandLabel.span (h : OperandLabel s key t) : Span s t := by
  obtain ⟨_,_,_,fields,_,_,rfl⟩ := h
  have moved := fields.invariant (fun _ q => Span s q) .advance fun _ _ _ _ first step => first.trans step.span
  exact moved.trans .advance

theorem operandLabel_iff : Reads Parser.operandLabel s key t ↔ OperandLabel s key t := by
  simp only [Parser.operandLabel,reads_bind,fieldLabel_iff,labelFields_iff,reads_peek,reads_expect,
    reads_pure,and_assoc,exists_and_left,exists_eq_left']
  unfold OperandLabel
  constructor
  · rintro ⟨valid,_,_,fields,colon,rfl,_,rfl⟩
    exact ⟨_,_,valid,fields,colon,rfl,rfl⟩
  · rintro ⟨_,_,valid,fields,colon,rfl,rfl⟩
    exact ⟨valid,_,_,fields,colon,rfl,(),rfl⟩

def ActualValue (logical : Bool) (child : ExprRule) : ExprRule := fun m s e t =>
  if logical && s.separatedMode s.pos then
    ∃ value, child m (advance (advance s)) value t ∧ e = .unary (token s) value
  else child m s e t

private theorem actualValue_iff : Reads (Parser.actualValue mode expression) s e t ↔ ActualValue mode ReadExpr 1 s e t := by
  simp only [Parser.actualValue,ActualValue,reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  split
  · simp only [reads_bind,reads_take,reads_discard,reads_pure,ReadExpr,and_assoc,exists_and_left,exists_eq_left']
    simp only [←and_assoc,exists_eq_right',eq_comm,exists_const]
  · simp [ReadExpr]

def CallActual (logical : Bool) (child : ExprRule) : ExprRule := fun m s e t =>
  if logical && s.hasOperandLabel then
    ∃ key u, OperandLabel s key u ∧ ∃ value, ActualValue logical child m u value t ∧ e = .binary key.2 (.name key.1) value
  else if logical && (token s).text == ".." then Remaining s e t else ActualValue logical child m s e t

theorem argument_iff : Reads (Parser.argument mode) s e t ↔ CallActual mode ReadExpr 1 s e t := by
  rw [Parser.argument]
  simp only [CallActual,reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  split
  · simp only [reads_bind,operandLabel_iff,reads_pure,actualValue_iff,and_assoc,exists_and_left,exists_eq_left']
    simp only [←and_assoc,exists_eq_right',eq_comm]
  simp only [pure_bind,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  split
  · rename_i dots
    have := (Bool.and_eq_true_iff.mp dots).1
    subst mode
    simp only [pure_bind, reads_bind, reads_take, reads_peek, and_assoc, exists_and_left, exists_eq_left']
    rw [reads_ite, reads_ite, accept_bind]
    simp only [reads_ite,reads_bind,reads_peek,reads_syntaxError,reads_pure,projectedArgument_iff,bind_pure,
      and_assoc,exists_and_left,exists_eq_left',false_and,exists_false,and_false,or_false,↓reduceIte,Bool.false_eq_true]
    constructor
    · rintro (⟨end_,rfl,rfl⟩ | ⟨_,⟨root,path⟩ |
        ⟨_,⟨minus,valid,_,_,read,rfl,rfl⟩ | ⟨_,valid,_,_,read,rfl,rfl⟩⟩⟩)
      · exact .bare (by simpa using end_)
      · exact .source root path
      · obtain ⟨val,rfl⟩ := fill_iff.mp ⟨valid,read⟩
        exact .neg minus val
      · obtain ⟨val,rfl⟩ := fill_iff.mp ⟨valid,read⟩
        exact .pos val
    · intro h
      cases h with
      | bare close => exact .inl ⟨by simpa using close,rfl,rfl⟩
      | source root path =>
        refine .inr ⟨?_,.inl ⟨root,path⟩⟩
        simp only [Bool.or_eq_true,beq_iff_eq]
        rintro (close|close) <;> unfold projected at root <;> rw [close] at root <;> contradiction
      | pos value =>
        obtain ⟨valid,read⟩ := fill_iff.mpr ⟨value,rfl⟩
        have start : (token (advance s)).text ∉ [")",",","-"] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false]
          rintro (w | w | w) <;> unfold permitted at valid <;> rw [w] at valid <;> contradiction
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at start
        exact .inr ⟨by simp [start.1,start.2.1],.inr ⟨excludes_source valid,.inr ⟨start.2.2,valid,_,_,read,rfl,rfl⟩⟩⟩
      | neg minus value =>
        obtain ⟨valid,read⟩ := fill_iff.mpr ⟨value,rfl⟩
        exact .inr ⟨by simp [minus],.inr ⟨by rw [minus]; decide,.inl ⟨minus,valid,_,_,read,rfl,rfl⟩⟩⟩
  · simp [actualValue_iff]

end ViveProofs.Parser
