-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.State
import ViveProofs.Parser.Priority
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

def SignedCell (s : Cursor) (e : Expr) : Prop :=
  let digits := {token s with text := (token s).text.drop 1}
  if digits.isDecimal then e = .unary {token s with text := "-"} (.name digits)
  else ∃ n, Integer digits.text n ∧ e = .unary {token s with text := "-"} (.literal digits n)

inductive FillLiteral (negative : Bool) (s : Cursor) : Expr → Prop
  | integer (digit : (token s).text.front.isDigit) (plain : (token s).isDecimal = false)
      (num : Integer (token s).text n) : FillLiteral negative s (.literal (token s) n)
  | decimal (dec : (token s).isDecimal) : FillLiteral negative s (.name (token s))
  | supplied (pos : negative = false) (cell : (token s).negativeCell) (num : SignedCell s e) :
      FillLiteral negative s e
  | boolean (pos : negative = false) (bool : (token s).text = "true" ∨ (token s).text = "false") :
      FillLiteral negative s (.boolean (token s).toSite ((token s).text == "true"))

def projected (s : Cursor) :=
  Frame.placeWord (token s).text && !booleanWord (token s).text

def RangeSource (s : Cursor) (e : Expr) (t : Cursor) : Prop :=
  ∃ xs, Fields (advance s) xs t ∧
    xs.foldl (fun src t => selectedField s.values? src t.unquoted) (s.placeExpr (token s).receiverName) = e

theorem rangeSource_iff : Reads Parser.rangeSource s e t ↔ RangeSource s e t := by
  have eq : Parser.rangeSource = (do
      let root ← take
      let c ← get
      Pass.Recursion.loop (fieldStep identifier (fun src t => selectedField c.values? src t.unquoted))
        (c.placeExpr root.receiverName)) := by
    unfold Parser.rangeSource fieldStep
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq]
  simp only [reads_bind,reads_take,reads_get,fieldLoop_iff (fun _ _ _ => reads_identifier),and_assoc,exists_and_left,exists_eq_left']
  rfl

def ProjectedArgument (gap : Token) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ source, RangeSource s source t ∧ .field source gap = e

theorem projectedArgument_iff : Reads (Parser.projectedArgument gap) s e t ↔ ProjectedArgument gap s e t := by
  simp [Parser.projectedArgument, ProjectedArgument, reads_bind, rangeSource_iff, reads_pure, ←and_assoc]

inductive Remaining (s : Cursor) : Expr → Cursor → Prop
  | bare (close : (token (advance s)).text = ")" ∨ (token (advance s)).text = ",") :
      Remaining s (.name (token s)) (advance s)
  | source (root : projected (advance s)) (path : ProjectedArgument (token s) (advance s) val t) :
      Remaining s val t
  | pos (value : FillLiteral false (advance s) val) :
      Remaining s (.unary (token s) ((token (advance s)).integerValue val)) (advance (advance s))
  | neg (minus : (token (advance s)).text = "-") (value : FillLiteral true (advance (advance s)) val) :
      Remaining s (.unary (token s) (.unary (token (advance s)) ((token (advance (advance s))).integerValue val)))
        (advance (advance (advance s)))

theorem Remaining.afterHead (h : Remaining s e t) : Span (advance s) t := by
  cases h
  · exact .refl
  · rename_i path
    obtain ⟨_,⟨_,links,_⟩,_⟩ := path
    exact Span.advance.trans links.span
  · exact .advance
  · exact Span.advance.trans .advance

theorem Remaining.span (h : Remaining s e t) : Span s t := Span.advance.trans h.afterHead

private theorem numeric (d : (token s).text.front.isDigit) :
    Reads (primary (token s) (token s).text) s e t ↔
      (if (token s).isDecimal then e = .name (token s)
       else ∃ n, Integer (token s).text n ∧ e = .literal (token s) n) ∧ t = advance s := by
  have unquoted : Vive.Core.ByteLiterals.quoted (token s).text = false := by
    have mark : (token s).text.front ≠ '"' := fun eq => by rw [eq] at d; contradiction
    have prefix_ : (token s).text.front ≠ 'b' := fun eq => by rw [eq] at d; contradiction
    simp [Vive.Core.ByteLiterals.quoted,Vive.Core.ByteLiterals.binary,mark,prefix_]
  rw [primary] <;> try solve | intro h; rw [h] at d; contradiction
  cases dec : (token s).isDecimal <;>
    simp [d,unquoted,integer_read,eq_comm,and_assoc,exists_and_left] <;> simp [and_comm,and_left_comm,and_assoc]

theorem signedCell_iff (cell : (token s).negativeCell) :
    Reads (primary (token s) (token s).text) s e t ↔ SignedCell s e ∧ t = advance s := by
  have mark : (token s).text.front = '-' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cell).1
  have digit : (token s).text.front.isDigit = false := by rw [mark]; decide
  have unquoted : Vive.Core.ByteLiterals.quoted (token s).text = false := by
    simp [Vive.Core.ByteLiterals.quoted,Vive.Core.ByteLiterals.binary,mark]
  have decimal : (token s).isDecimal = false := by simp [Token.isDecimal,Token.isBase10,digit]
  rw [primary] <;> try solve | intro h; unfold Token.negativeCell negativeCell at cell; rw [h] at cell; contradiction
  by_cases dec : ({token s with text := (token s).text.drop 1} : Token).isDecimal = true <;>
    simp [SignedCell,dec,digit,decimal,unquoted,cell,integer_read,eq_comm,and_assoc,exists_and_left] <;>
    simp [and_comm,and_left_comm,and_assoc]

private def permitted (negative : Bool) (s : Cursor) :=
  (token s).text.front.isDigit || (!negative && ((token s).negativeCell || (token s).text == "true" || (token s).text == "false"))

private theorem truth (h : (token s).text = "true" ∨ (token s).text = "false") :
    Reads (primary (token s) (token s).text) s e t ↔
      e = .boolean (token s).toSite ((token s).text == "true") ∧ t = advance s := by
  rcases h with h | h <;> rw [h,primary] <;> simp [h,eq_comm,and_comm]

private theorem fill_iff : permitted negative s ∧ Reads (primary (token s) (token s).text) s e t ↔
    FillLiteral negative s e ∧ t = advance s := by
  simp only [or_assoc,permitted,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · rintro ⟨d | ⟨pos,cell|word⟩,read⟩
    · obtain ⟨value,rfl⟩ := (numeric d).mp read
      split at value
      · subst e; exact ⟨.decimal (by assumption),rfl⟩
      · obtain ⟨_,num,rfl⟩ := value
        exact ⟨.integer d (Bool.eq_false_iff.mpr (by assumption)) num,rfl⟩
    · obtain ⟨num,rfl⟩ := (signedCell_iff cell).mp read
      exact ⟨.supplied pos cell num,rfl⟩
    · obtain ⟨rfl,rfl⟩ := (truth word).mp read
      exact ⟨.boolean pos word,rfl⟩
  · rintro ⟨value,rfl⟩
    cases value with
    | integer d plain num => exact ⟨.inl d, (numeric d).mpr ⟨by simp [plain,num],rfl⟩⟩
    | decimal dec =>
      have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp dec).1).1
      exact ⟨.inl d, (numeric d).mpr ⟨by simp [dec],rfl⟩⟩
    | supplied pos cell num => exact ⟨.inr ⟨pos,.inl cell⟩,(signedCell_iff cell).mpr ⟨num,rfl⟩⟩
    | boolean pos word => exact ⟨.inr ⟨pos,.inr word⟩,(truth word).mpr ⟨rfl,rfl⟩⟩

private theorem excludes_source (h : permitted neg s) : ¬ projected s := by
  simp only [or_assoc,permitted,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with digit | ⟨_,cell|yes|no⟩
  · intro projected_
    have allowed := (Bool.and_eq_true_iff.mp projected_).1
    simp only [Frame.placeWord,Frame.quotedName,Frame.placeName,Bool.or_eq_true,beq_iff_eq] at allowed
    obtain (valid | key) | quote := allowed
    · have initial := ((Grammar.Lexical.name_iff _ _).mp valid).initial
      simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at digit
      exact Grammar.Lexer.digit_not_letter (.inl digit) ((Grammar.Lexer.lead_letter _).mpr initial)
    · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp key).1] at digit
      contradiction
    · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp quote).1] at digit
      contradiction
  · intro projected_
    have mark : (token s).text.front = '-' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cell).1
    have allowed := (Bool.and_eq_true_iff.mp projected_).1
    have distinct : '-' ≠ Vive.Identifier.privatePrefix.front := by decide
    simp [Frame.placeWord,Frame.quotedName,Frame.placeName,Frame.privateName,Vive.Identifier.privateName,mark,distinct] at allowed
    have initial := ((Grammar.Lexical.name_iff _ _).mp allowed).initial
    rw [mark] at initial
    exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '-') initial
  · simp [projected,booleanWord,yes]
  · simp [projected,booleanWord,no]

theorem fieldLabel_iff (spelling : Token → Token) : Reads (Parser.fieldLabel spelling) s x t ↔
    Vive.Identifier.valid (spelling (token s)).text ∧ spelling (token s) = x ∧ advance s = t := by
  simp [Parser.fieldLabel,reads_bind,reads_take,reads_ite,reads_pure,reads_syntaxError,and_assoc]

def LabelName (name : String) :=
  Vive.Identifier.valid name ∨ (name.front = '`' ∧ Vive.Identifier.valid (Vive.Identifier.inside name) true)

theorem LabelName.named (h : LabelName name) : Named s name := h.imp_right Or.inl

theorem callLabel_iff (spelling : Token → Token) : Reads (Parser.fieldLabel spelling true) s x t ↔
    LabelName (spelling (token s)).text ∧ (spelling (token s)).unquoted = x ∧ advance s = t := by
  simp [Parser.fieldLabel,Frame.quotedName,LabelName,reads_bind,reads_take,reads_ite,reads_pure,
    reads_syntaxError,and_assoc]

/-- Labels describe the callee. Every component uses field-name
    authority without consulting the caller's visible places. -/
def LabelField (name : String) (s : Cursor) (out : ForInStep String) (t : Cursor) :=
  if (token s).text = "." then
    LabelName (token (advance s)).text ∧
      advance (advance s) = t ∧ .yield (name ++ "." ++ (token (advance s)).unquoted.text) = out
  else .done name = out ∧ s = t

private theorem LabelField.span (h : LabelField name s out t) : Span s t := by
  unfold LabelField at h
  split at h
  · rw [← h.2.1]; exact Span.advance.trans .advance
  · rw [← h.2]; exact .refl

private def labelStep (name : String) : Parse (ForInStep String) := do
  if ← accept "." then return .yield (name ++ "." ++ (← Parser.fieldLabel id true).text)
  return .done name

private theorem labelStep_iff : Reads (labelStep name) s out t ↔ LabelField name s out t := by
  rw [labelStep,accept_bind]
  by_cases dot : (token s).text = "." <;>
    simp [LabelField,reads_bind,callLabel_iff,dot,and_assoc,exists_and_left]

private theorem labelFields_iff : Reads (dottedFields (Parser.fieldLabel id true) name) s text t ↔
    Steps LabelField name s text t := by
  have eq : dottedFields (Parser.fieldLabel id true) name = Pass.Recursion.loop labelStep name := by
    unfold dottedFields labelStep
    simp only [pure_bind,bind_pure]
    rfl
  rw [eq,loop_iff]
  exact Steps.congr (fun _ _ _ _ => labelStep_iff)

def OperandLabel (s : Cursor) (key : Token × Token) (t : Cursor) :=
  ∃ text u, LabelName (token s).operandName.text ∧ Steps LabelField (token s).operandName.unquoted.text (advance s) text u ∧
    (token u).text = ":" ∧ key = ({(token s).operandName.unquoted with text},token u) ∧ t = advance u

theorem OperandLabel.span (h : OperandLabel s key t) : Span s t := by
  obtain ⟨_,_,_,fields,_,_,rfl⟩ := h
  have moved := fields.invariant (fun _ q => Span s q) .advance fun _ _ _ _ first step => first.trans step.span
  exact moved.trans .advance

theorem operandLabel_iff : Reads Parser.operandLabel s key t ↔ OperandLabel s key t := by
  simp only [Parser.operandLabel,reads_bind,callLabel_iff,labelFields_iff,reads_peek,reads_expect,
    reads_pure,and_assoc,exists_and_left,exists_eq_left']
  unfold OperandLabel
  constructor
  · rintro ⟨valid,_,_,fields,colon,rfl,_,rfl⟩
    exact ⟨_,_,valid,fields,colon,rfl,rfl⟩
  · rintro ⟨_,_,valid,fields,colon,rfl,rfl⟩
    exact ⟨valid,_,_,fields,colon,rfl,(),rfl⟩

def CallActual (child : ExprRule) : ExprRule := fun m s e t =>
  if s.hasOperandLabel then
    ∃ key u, OperandLabel s key u ∧ ∃ value, child m u value t ∧ e = .binary key.2 (.name key.1) value
  else if (token s).text == ".." then (token s).lexical ∧ Remaining s e t else child m s e t

theorem argument_iff : Reads Parser.argument s e t ↔ CallActual ReadExpr 1 s e t := by
  rw [Parser.argument]
  simp only [CallActual,reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  split
  · simp only [reads_bind,operandLabel_iff,reads_pure,ReadExpr,and_assoc,exists_and_left,exists_eq_left']
    simp only [←and_assoc,exists_eq_right',eq_comm]
  simp only [pure_bind,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  split
  · rename_i dots
    simp only [pure_bind, reads_bind, reads_takeKeyword, reads_peek, and_assoc, exists_const,exists_and_left, exists_eq_left']
    apply and_congr_right
    intro _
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
          rintro (w | w | w) <;> unfold permitted Token.negativeCell negativeCell at valid <;> rw [w] at valid <;> contradiction
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at start
        exact .inr ⟨by simp [start.1,start.2.1],.inr ⟨excludes_source valid,.inr ⟨start.2.2,valid,_,_,read,rfl,rfl⟩⟩⟩
      | neg minus value =>
        obtain ⟨valid,read⟩ := fill_iff.mpr ⟨value,rfl⟩
        exact .inr ⟨by simp [minus],.inr ⟨by rw [minus]; decide,.inl ⟨minus,valid,_,_,read,rfl,rfl⟩⟩⟩
  · simp [ReadExpr]

end ViveProofs.Parser
