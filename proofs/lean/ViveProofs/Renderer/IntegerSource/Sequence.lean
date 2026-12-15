-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource.Reader
import ViveProofs.Renderer.IntegerSource.Expressions
import ViveProofs.Renderer.Operands.Control

/-! A sequence of parsed actions, its declaration scope, and the
    guard that terminates the recursive fragment reader. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Vive.C.Scalar (Token Tokens TokenReader CType Action)
open Vive.C.Scalar.Parser

variable {ctx : Scope}

/-- Each action consumes exactly its own tokens in an arbitrary
    enclosing worker. -/
inductive Body (ctx : Scope) : Tokens → List Action → Prop where
  | empty : Body ctx [] []
  | step (ok : ∀ rest, action ctx (ts++rest) = some (a,rest)) (more : Body ctx us rows) :
      Body ctx (ts++us) (a::rows)

theorem Body.append (a : Body ctx ts rows) (b : Body ctx us more) : Body ctx (ts++us) (rows++more) := by
  induction a with
  | empty => exact b
  | step ok _ ih => simpa only [List.cons_append,List.append_assoc] using Body.step ok ih

theorem Body.consume (code : Body ctx ts rows) (enough : ts.length ≤ n) (stop : action ctx rest = none) :
    actions ctx (.count n) (ts++rest) = (rows,rest) := by
  induction code generalizing n with
  | empty => cases n <;> simp [Vive.C.Fuel.count,actions,TokenReader.collect_more,stop] <;> rfl
  | @step xs a us more one _ ih =>
    have pos : 0 < xs.length := List.length_pos_iff.mpr (fun eq => by
      subst xs
      have bad := one []
      contradiction)
    rw [List.length_append] at enough
    cases n with
    | zero => omega
    | succ k =>
      rw [List.append_assoc,Vive.C.Fuel.count,actions,TokenReader.collect_more,one]
      simp [ih (n := k) (by omega)]

private def OnlyOne (ts : Tokens) := ∀ a b rest, ts ≠ .name a :: .name b :: rest

private theorem Body.onlyOne (body : Body ctx ts rows) (h : OnlyOne rest) : OnlyOne (ts++rest) := by
  cases body with
  | empty => exact h
  | @step xs _ ys _ one _ =>
    intro a b tail eq
    have ok := one (ys++rest)
    rw [←List.append_assoc,eq,two_names] at ok
    contradiction

private theorem next_decl (h : OnlyOne ts) : declarations ctx types ts = some (ctx,types,ts) := by
  rw [declarations]
  intro a b rest eq
  exact h _ _ _ eq

private theorem next_const (h : OnlyOne ts) : constants ctx types ts = some (ctx,types,[],ts) := by
  rw [constants]
  · intro rest eq
    exact h _ _ _ eq
  · intro a rest eq
    exact h _ _ _ eq

theorem Body.brace (body : Body scope ts rows) (ty_ : CType.parse? name = some ty)
    (after : jump suffix_ = some (label,rest)) :
    fragment (.symbol "{" :: .name name :: .name "value" :: .symbol ";" :: (ts ++ .symbol "}" :: suffix_)) =
      some (⟨[ty],rows,label⟩,rest) := by
  let src := ts ++ .symbol "}" :: suffix_
  let all_ := Token.name name :: .name "value" :: .symbol ";" :: src
  have tab : staticTable all_ = some ({},all_) := by simp [staticTable,staticTable.header,all_]
  have once : OnlyOne src := body.onlyOne (by simp [OnlyOne])
  have parse : declarations {} [] all_ = some (scope,[ty],src) := by
    unfold all_
    rw [declarations,ty_]
    simp [Scope.contains,guard,valid.ok,next_decl once,scope]
  have rows_ : actions scope (.length src) src = (rows,.symbol "}" :: suffix_) := body.consume (by simp [src]) rfl
  change fragment (.symbol "{" :: all_) = _
  simp [fragment,tab,parse,next_const once,rows_,after]

/-- Adjacent statements can be concatenated without changing the
    lexical meaning of their final token. -/
def Code (ctx : Scope) (text : String) (rows : List Action) :=
  ∃ ts, Lexer.Lexed text ts ∧ (∀ next, Lexer.Boundary ts.getLast? next) ∧ Body ctx ts rows

theorem Code.empty : Code ctx "" [] :=
  ⟨[],Lexer.tokenize_iff.mp rfl,fun _ => rfl,.empty⟩

theorem Code.single (lex : Lexer.Lexed text ts) (last : ts.getLast? = some (.symbol ";"))
    (read_ : ∀ tail, action ctx (ts++tail) = some (a,tail)) : Code ctx text [a] :=
  ⟨ts,lex,fun _ => last.symm ▸ Lexer.followed (c := ';') (by decide),by simpa using Body.step read_ .empty⟩

theorem Code.concat (a : Code ctx sa xs) (b : Code ctx sb ys) : Code ctx (sa++sb) (xs++ys) := by
  obtain ⟨ts,lex,last,first⟩ := a
  obtain ⟨us,more,end_,second⟩ := b
  refine ⟨_,lex.append more (last _),?_,first.append second⟩
  cases us with
  | nil => simpa using last
  | cons u us => simpa using end_

theorem Code.pad (code : Code ctx text rows) : Code ctx (text ++ " ") rows := by
  obtain ⟨ts,lex,last,body⟩ := code
  refine ⟨ts,?_,last,body⟩
  simpa using lex.spaced (show Lexer.Lexed "" [] from Lexer.tokenize_iff.mp rfl)

end ViveProofs.Renderer.IntegerSource
