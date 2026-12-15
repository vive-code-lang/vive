-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Readback.Names
import ViveProofs.Renderer.Operands.Phrase

/-! Reparse calls with two word arguments, including the selected
    word of a double-width product. -/
namespace ViveProofs.Renderer.Words.Readback
open Vive.C.Scalar (Expr Token Tokens CType)
open Vive.C.Scalar.Parser (head readCall Scope)
open Vive.C.Scalar.TokenReader (argumentPair)
variable {scope : Scope}
open Grammar.Lexical (Name)
open Operands (Primary Simple NoPostfix Standalone Closed)
open Vive.C.Scalar.WordHelper (Kind)
open Vive.C.Scalar.WordProduct (full high low)

private abbrev term (n : Nat) (scope : Scope) := Vive.C.Scalar.Parser.read (.count n) scope 1

private structure Call (id_ : String) (suffix_ : Tokens) (f : Expr → Expr → Expr) : Prop where
  notType : CType.parse? id_ = none
  parses : ∀ {scope n left right tail x y}, term n scope left = some (x,.symbol "," :: right) →
    term n scope right = some (y,.symbol ")" :: suffix_ ++ tail) →
    head (.count (n+1)) scope (.name id_ :: .symbol "(" :: left) = some (f x y,tail)

private theorem ordinary (id_ : String) (h : id_ ≠ "sizeof") :
    head (.count (n+1)) scope (.name id_ :: .symbol "(" :: tail) = readCall (term n scope) scope id_ tail := by
  rw [Vive.C.Fuel.count,head] <;> simp [h]

private theorem helper (ok : Kind.parse? name_ = some fn) : Call name_ [] fn.call := by
  obtain ⟨size,sel,sel32,prod,builtin,count,noMacro,ty⟩ := named ok
  refine ⟨ty,?_⟩
  intro scope n left right tail x y a b
  rw [ordinary _ size]
  unfold readCall argumentPair
  simp only [Bool.or_eq_true,beq_iff_eq,noMacro,sel,sel32,or_self,builtin,count,prod,↓reduceIte,ok,
    a,b,List.nil_append,Option.bind_eq_bind,Option.some_bind]
  rfl

private theorem product (upper : Bool) :
    Call "vv_word_product" [.symbol ".",.name (if upper then "hi" else "lo")]
      (fun x y => (if upper then high else low) (full x y)) := by
  refine ⟨rfl,?_⟩
  intro scope n left right tail x y a b
  rw [ordinary _ (by decide)]
  unfold readCall argumentPair
  cases upper <;> simp [Vive.C.Scalar.Parser.macroType?,Vive.C.Scalar.Counter.builtin?,Vive.C.Scalar.Counter.parse?,a,b,Vive.C.Scalar.WordProduct.field?]

private def args (id_ : String) (xs ys : Tokens) :=
  [.name id_,.symbol "("] ++ xs ++ [.symbol ","] ++ ys ++ [.symbol ")"]

private theorem Call.primary (h : Call id_ suffix_ f) (a : Primary xs x scope) (b : Primary ys y scope) :
    Primary (args id_ xs ys ++ suffix_) (f x y) scope := by
  refine ⟨by simp [args],?_,?_⟩
  · intro ty eq
    cases Token.name.inj (Option.some.inj eq)
    exact h.notType
  intro n rest room _
  simp only [args,List.length_append,List.length_cons,List.length_nil] at room
  cases n with
  | zero => omega
  | succ n =>
    let tail := .symbol ")" :: suffix_ ++ rest
    let mid := ys ++ tail
    have l := a.read (p := 1) (n := n) (tail := .symbol "," :: mid) (by omega)
      (by simp [NoPostfix,Standalone,Closed]) rfl
    have r := b.read (p := 1) (n := n) (tail := tail) (by omega) (Operands.closing _) rfl
    simpa only [args,List.append_assoc,List.cons_append,List.nil_append,mid,tail] using h.parses l r

private theorem lexed (name_ : Name id_) (a : Lexer.Lexed left xs) (b : Lexer.Lexed right ys) :
    Lexer.Lexed (id_ ++ "(" ++ left ++ ", " ++ right ++ ")") (args id_ xs ys) := by
  have comma : Lexer.Lexed "," [.symbol ","] := Lexer.tokenize_iff.mp rfl
  have arg := a.terminated comma (c := ',') (by decide) rfl
  have args_ := (arg.spaced b).group
  have code := (Lexer.name name_).terminated args_ (c := '(') (by decide) rfl
  rw [show ", " = "," ++ " " from rfl]
  simpa only [String.append_assoc,List.append_assoc,args,List.cons_append,List.nil_append] using code

theorem call (name_ : Name id_) (ok : Kind.parse? id_ = some fn) (a : Simple left x scope) (b : Simple right y scope) :
    Simple (id_ ++ "(" ++ left ++ ", " ++ right ++ ")") (fn.call x y) scope := by
  obtain ⟨xs,sourceX,x_⟩ := a
  obtain ⟨ys,sourceY,y_⟩ := b
  exact ⟨_,lexed name_ sourceX sourceY,by simpa using (helper ok).primary x_ y_⟩

theorem productWord (upper : Bool) (a : Simple left x scope) (b : Simple right y scope) :
    Simple ("vv_word_product(" ++ left ++ ", " ++ right ++ (if upper then ").hi" else ").lo"))
      ((if upper then high else low) (full x y)) scope := by
  obtain ⟨xs,sourceX,x_⟩ := a
  obtain ⟨ys,sourceY,y_⟩ := b
  let name := if upper then "hi" else "lo"
  have field : Lexer.Lexed ("." ++ name) [.symbol ".",.name name] := by
    cases upper <;> exact Lexer.tokenize_iff.mp rfl
  have code := (lexed product_name sourceX sourceY).followed field (c := ')')
    (by simp only [args,List.getLast?_append]; rfl) (by decide)
  rw [show "vv_word_product(" = "vv_word_product" ++ "(" from rfl,
    show (if upper then ").hi" else ").lo") = ")" ++ ("." ++ name) by cases upper <;> rfl]
  exact ⟨_,by simpa only [String.append_assoc] using code,(product upper).primary x_ y_⟩

end ViveProofs.Renderer.Words.Readback
