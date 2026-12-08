-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Head
import ViveProofs.Text.Prefix

/-! Membership in the logical reader. The right operand can be a
    quoted token, a list of integer constants, or an interval with
    two expressions whose operators bind tighter than comparison. -/
namespace ViveProofs.Parser.Logical
open Vive.Surface
open Vive.Surface.Parser (membership)
open Grammar.Lexical (Integer)
open Pass.Recursion (loop)
open scoped Pass.Recursion

def Opened (s : Cursor) (name : String) (n : Nat) :=
  s.hasPlace name = false ∧ s.fieldNames.contains name = false ∧
    ∃ names, s.values? = some names ∧ names.find? name = .ok (some n)

def used (s : Cursor) (tok : Token) := {s with usedMembers := s.usedMembers.insert tok.text tok}

def imported (tok : Token) (n : Nat) := Expr.literal {tok with text := toString n} n

inductive SetValue (tok : Token) (s : Cursor) : Expr → Cursor → Prop
  | negative (sign : tok.text = "-") (integer : Integer (token s).text n) :
      SetValue tok s (.unary tok (.literal (token s) n)) (advance s)
  | number (digit : tok.text.front.isDigit) (integer : Integer tok.text n) : SetValue tok s (.literal tok n) s
  | name (digit : tok.text.front.isDigit = false) (valid : validName tok.text) (found : Opened s tok.text n) :
      SetValue tok s (imported tok n) (used s tok)

theorem SetValue.span (h : SetValue tok s x t) : Span s t := by
  cases h with
  | negative => exact .advance
  | number | name => exact ⟨rfl, Nat.le_refl _⟩

private theorem opens : s.openedMember? name = .ok (some n) ↔ Opened s name n := by
  unfold Cursor.openedMember? Cursor.shadows Opened
  cases s.values? <;> cases s.hasPlace name <;> cases s.fieldNames.contains name <;> simp

private theorem read_opened :
    Reads (openedLiteral? tok) s (some x) u ↔ ∃ n, Opened s tok.text n ∧ x = imported tok n ∧ u = used s tok := by
  unfold openedLiteral?
  have unit (p : Unit → Prop) : (∃ x, p x) ↔ p () := by
    constructor
    · rintro ⟨⟨⟩,h⟩; exact h
    · exact fun h => ⟨(),h⟩
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left',← opens]
  cases s.openedMember? tok.text with
  | error _ => simp
  | ok value => cases value <;> simp [unit, reads_modify, imported, used, eq_comm, and_comm]

theorem setValue_iff : Reads (Vive.Surface.Parser.setMember tok) s x t ↔ SetValue tok s x t := by
  unfold Vive.Surface.Parser.setMember
  by_cases minus : tok.text = "-"
  · simp [minus,reads_bind,reads_take,integer_read,reads_pure,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,value,rfl,rfl⟩; exact .negative minus value
    · intro h
      cases h with
      | negative _ integer => exact ⟨_,integer,rfl,rfl⟩
      | number digit _ => rw [minus] at digit; contradiction
      | name _ valid _ => rw [minus] at valid; contradiction
  simp only [beq_iff_eq,minus,↓reduceIte]
  by_cases digit : tok.text.front.isDigit = true
  · simp [digit,reads_bind,integer_read,reads_pure,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,value,rfl,rfl⟩; exact .number digit value
    · intro h
      cases h with
      | negative sign _ => contradiction
      | number _ integer => exact ⟨_,integer,rfl,rfl⟩
      | name other _ _ => simp_all
  · have small : tok.text.front.isDigit = false := Bool.eq_false_iff.mpr digit
    by_cases valid : validName tok.text = true
    · simp [small, valid,reads_bind,Option.exists,reads_pure,read_opened,and_assoc,exists_and_left]
      constructor
      · rintro ⟨_,found,rfl,rfl⟩; exact .name small valid found
      · intro h
        cases h with
        | negative sign _ => contradiction
        | number digit _ => contradiction
        | name _ _ found => exact ⟨_,found,rfl,rfl⟩
    · simp [small, valid]
      intro h
      cases h <;> contradiction

inductive Element (xs : Array Expr) (s : Cursor) : ForInStep (Array Expr) → Cursor → Prop
  | last (value : SetValue (token s) (advance s) x t) (end_ : (token t).text = "]") :
      Element xs s (.done (xs.push x)) (advance t)
  | more (value : SetValue (token s) (advance s) x t) (comma : (token t).text = ",") :
      Element xs s (.yield (xs.push x)) (advance t)

inductive Elements (lhs : Expr) (s : Cursor) : Array Expr → Cursor → Prop
  | empty (end_ : (token s).text = "]") : Elements lhs s #[lhs] (advance s)
  | items (start : (token s).text ≠ "]") (values : Steps Element #[lhs] s xs t) : Elements lhs s xs t

theorem Elements.span (h : Elements lhs s xs t) : Span s t := by
  cases h with
  | empty _ => exact .advance
  | items _ read =>
    have value (xs) : Lifts (Element xs) (Element xs) s t := by
      intro a x b h
      refine .known ?_ h
      cases h with
      | last v _ | more v _ => exact (Span.advance.trans v.span).trans .advance
    exact (Lifts.steps value read).span

inductive Membership (child : ExprRule) (op : Token) (lhs : Expr) (s : Cursor) : Expr → Cursor → Prop
  | bytes (quote : (token s).text.startsWith "\"") :
      Membership child op lhs s (.call {op with text := "in bytes"} #[lhs,.name (token s)]) (advance s)
  | list (bracket : (token s).text = "[") (values : Elements lhs (advance s) xs t) :
      Membership child op lhs s (.call {op with text := "in []"} xs) t
  | range (plain : (token s).text.startsWith "\"" = false) (bound : (token s).text ≠ "[")
      (low : child 5 s a u) (dots : (token u).text = ".." ∨ (token u).text = "..=")
      (high : child 5 (advance u) b t) :
      Membership child op lhs s (.call {op with text := "in " ++ (token u).text} #[lhs,a,b]) t

theorem member_lifts {child other : ExprRule} (f : Lifts (child 5) (other 5) lo hi) (op lhs) :
    Lifts (Membership child op lhs) (Membership other op lhs) lo hi := by
  intro s x t read
  cases read with
  | bytes quote => exact .known .advance (.bytes quote)
  | list bracket vals => exact .known (Span.advance.trans vals.span) (.list bracket vals)
  | range plain bound a dots b =>
    exact ((f a).after .advance).seq (f b) fun x y => .range plain bound x dots y

private theorem run (op lhs) :
    ∃ step : Array Expr → Parse (ForInStep (Array Expr)),
      (membership op lhs = (do
        if (← peek).text.startsWith "\"" then
          return .call {op with text := "in bytes"} #[lhs,.name (← take)]
        if ← accept "[" then
          let mut args := #[lhs]
          unless ← accept "]" do args ← loop step args
          return .call {op with text := "in []"} args
        let low ← expression 5
        let inclusive ← accept "..="
        unless inclusive do expect ".."
        let high ← expression 5
        return .call {op with text := if inclusive then "in ..=" else "in .."} #[lhs,low,high])) ∧
      (∀ xs s out t, Reads (step xs) s out t ↔ Element xs s out t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [Parser.membership]
    simp only [forIn_eq,bind_pure]
    exact rfl
  · intro xs s out t
    simp only [reads_bind,reads_take,reads_ite,reads_pure,reads_syntaxError,setValue_iff,
      reads_expect,accept_bind,and_assoc,exists_and_left,exists_eq_left']
    simp [and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,_,value,⟨_,comma,rfl,rfl⟩ | ⟨stop,rfl,rfl⟩⟩
      · exact .more value comma
      · exact .last value stop
    · intro h
      cases h with
      | more value comma => exact ⟨_,_,value,.inl ⟨by simp [comma],comma,rfl,rfl⟩⟩
      | last value close => exact ⟨_,_,value,.inr ⟨close,rfl,rfl⟩⟩

private theorem unquoted : "[".startsWith "\"" = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨rest,eq⟩ := (Text.startsWith_iff _ _).mp h
  change ['['] = '"' :: rest at eq
  cases eq

theorem membership_iff : Reads (membership op lhs) s e t ↔ Membership ReadExpr op lhs s e t := by
  obtain ⟨step,eq,rule⟩ := run op lhs
  rw [eq]
  simp only [reads_bind,reads_peek,reads_take,reads_ite,reads_expect,reads_pure,accept_bind,
    and_assoc,exists_and_left,exists_eq_left',loop_iff,Steps.congr rule]
  simp [and_assoc,exists_and_left]
  constructor
  · rintro (⟨quote,rfl,rfl⟩ | ⟨plain,rest⟩)
    · exact .bytes quote
    rcases rest with ⟨start,_,u,lo,rest⟩ | ⟨bracket,rest⟩
    · rcases rest with ⟨_,dots,_,hi,rfl⟩ | ⟨dots,_,hi,rfl⟩
      · rw [show "in .." = "in " ++ (token u).text by rw [dots]; rfl]
        exact .range plain start lo (.inl dots) hi
      · rw [show "in ..=" = "in " ++ (token u).text by rw [dots]; rfl]
        exact .range plain start lo (.inr dots) hi
    rcases rest with ⟨start,_,items,rfl⟩ | ⟨stop,rfl,rfl⟩
    · exact .list bracket (.items start items)
    · exact .list bracket (.empty stop)
  · intro h
    cases h with
    | bytes quote => exact .inl ⟨quote,rfl,rfl⟩
    | range plain start lo dots hi =>
      refine .inr ⟨plain,.inl ⟨start,_,_,lo,?_⟩⟩
      cases dots with
      | inl h => exact .inl ⟨by rw [h]; decide,h,_,hi,by rw [h]; rfl⟩
      | inr h => exact .inr ⟨h,_,hi,by rw [h]; rfl⟩
    | list bracket vals =>
      refine .inr ⟨by simpa [bracket] using unquoted,.inr ⟨bracket,?_⟩⟩
      cases vals with
      | empty end_ => exact .inr ⟨end_,rfl,rfl⟩
      | items start items => exact .inl ⟨start,_,items,rfl⟩

end ViveProofs.Parser.Logical
