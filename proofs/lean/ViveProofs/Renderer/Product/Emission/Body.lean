-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Emission.Local

/-! The C fragment binds the product once, writes both projections,
    and jumps while still inside the local scope. -/
namespace ViveProofs.Renderer.Product.Emission
open Vive.C.Scalar
open Vive.C.Scalar.Parser (expression fragment actions action jump constants declarations staticTable)
open Renderer.Operands (Simple Primary labels target control)
open IntegerSource (Code Body Captured)
open Vive.C (label)

private def declaration (xs ys : Tokens) :=
  initial ++ xs ++ [.symbol ","] ++ ys ++ [.symbol ")",.symbol ";"]

def block (x y : Expr) (rest : List Action) (yes : Nat) : Fragment :=
  ⟨[.uwide],.initializeConst 0 (WordProduct.full x y) :: rest,label yes⟩

private theorem body (left : Primary xs x localScope) (right : Primary ys y localScope)
    (code : Body localScope ts rows) (yes : Nat) (tail : Tokens) :
    fragment (.symbol "{" :: declaration xs ys ++ ts ++ labels yes ++ .symbol "}" :: tail) =
      some (block x y rows yes,tail) := by
  let follow := labels yes ++ .symbol "}" :: tail
  let more := ts ++ follow
  let second := ys ++ .symbol ")" :: .symbol ";" :: more
  let first := xs ++ .symbol "," :: second
  have l : expression localScope first = some (x,.symbol "," :: second) :=
    left.expression (by simp [Operands.NoPostfix,Operands.Standalone,Operands.Closed]) rfl
  have r : expression localScope second = some (y,.symbol ")" :: .symbol ";" :: more) :=
    right.expression (Operands.closing _) rfl
  have decl := initializes l r
  let start := initial ++ first
  have tab : staticTable start = some ({},start) := rfl
  have skip_ : declarations {} [] start = some ({},[],start) := rfl
  have stop : action localScope follow = none := IntegerSource.two_names _ _ _
  have consumed : actions localScope (.length more) more = (rows,follow) := code.consume (by simp [more]) stop
  have finish : jump follow = some (label yes,.symbol "}" :: tail) := target _ _
  have parse : fragment (.symbol "{" :: start) = some (block x y rows yes,tail) := by
    change constants {} [] start = _ at decl
    simp only [fragment,tab,skip_,decl,Option.bind_eq_bind,Option.some_bind,consumed,finish]
    rfl
  simpa only [declaration,start,first,second,more,follow,List.append_assoc,List.cons_append,List.nil_append] using parse

def intro_ := "{ const vv_product_words product = vv_word_product("

theorem capture (left : Simple a x localScope) (right : Simple b y localScope)
    (steps : Code localScope s rows) (yes : Nat) :
    Captured (intro_ ++ a ++ ", " ++ b ++ "); " ++ s ++ IntegerSource.jump yes ++ " }")
      (block x y rows yes) := by
  obtain ⟨xs,la,ra⟩ := left
  obtain ⟨ys,lb,rb⟩ := right
  obtain ⟨ts,ls,last,rs⟩ := steps
  have start : Lexer.Lexed intro_ (.symbol "{" :: initial) := Lexer.tokenize_iff.mp rfl
  have comma : Lexer.Lexed "," [.symbol ","] := Lexer.tokenize_iff.mp rfl
  have argsEnd : Lexer.Lexed ");" [.symbol ")",.symbol ";"] := Lexer.tokenize_iff.mp rfl
  have close : Lexer.Lexed "}" [.symbol "}"] := Lexer.tokenize_iff.mp rfl
  have first := start.followed la (c := '(') rfl (by decide)
  have args_ := (first.terminated comma (c := ',') (by decide) rfl).spaced lb
  have header := args_.terminated argsEnd (c := ')') (by decide) rfl
  have advance_ := ls.append (control yes) (last _)
  have code := (header.spaced advance_).spaced close
  refine ⟨.symbol "{" :: declaration xs ys ++ ts ++ labels yes ++ [.symbol "}"],?_,?_⟩
  · apply Lexer.tokenize_iff.mpr
    simp only [declaration,IntegerSource.jump,String.append_assoc,List.append_assoc,List.cons_append,List.nil_append] at code ⊢
    exact code
  · intro tail
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using body ra rb rs yes tail

end ViveProofs.Renderer.Product.Emission
