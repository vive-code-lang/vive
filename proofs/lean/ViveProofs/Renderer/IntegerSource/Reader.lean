-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import ViveProofs.Renderer.Operands.Names
import ViveProofs.Text.Suffix

/-! When a C expression starts with a keyword or an overflow
    builtin, the expression reader cannot accept it as a function call. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core
open Vive.C (Fuel)

open Vive.C.Scalar (Token Tokens CType Expr Object Action)
open Vive.C.Scalar.Parser

variable {ctx : Scope}

private theorem drop_expression (ts : Tokens) (no : ∀ k, head (.count k) ctx ts = none) : expression ctx ts = none := by
  rw [expression,Fuel.tokens,Fuel.count,Vive.C.Scalar.Parser.read,no]
  rfl

private theorem if_call (rest : Tokens) : expression ctx (.name "if" :: .symbol "(" :: rest) = none := by
  apply drop_expression
  intro k
  obtain ⟨_,_,m,_⟩ := ctx
  cases k <;> cases m <;> rfl

private theorem forms (ok : builtin? id_ = some op) :
    id_ = "__builtin_add_overflow" ∨ id_ = "__builtin_sub_overflow" ∨ id_ = "__builtin_mul_overflow" := by
  unfold builtin? at ok
  split at ok <;> simp_all

private theorem no_helper (ok : builtin? name_ = some op) : Vive.C.Scalar.WordHelper.Kind.parse? name_ = none := by
  have tail (s p : String) : s.endsWith p ↔ List.IsSuffix p.toList s.toList := by
    rw [Text.endsWith_iff]
    exact exists_congr fun _ => eq_comm
  have shift : Vive.C.Scalar.SignedShift.width? name_ = none := by
    simp only [Vive.C.Scalar.SignedShift.width?,tail]
    rcases forms ok with rfl|rfl|rfl <;> decide
  have packed : Vive.C.Scalar.Packed.parse? name_ = none := by
    rcases forms ok with rfl|rfl|rfl <;> rfl
  unfold Vive.C.Scalar.WordHelper.Kind.parse?
  rw [shift,packed]
  rfl

private theorem builtin_primary (ok : builtin? id_ = some op) (rest : Tokens) :
    head (.count (k+1)) ctx (.name id_ :: .symbol "(" :: rest) =
      (primary ctx (.name id_ :: .symbol "(" :: rest) >>= pure) := by
  obtain ⟨_,_,m,_⟩ := ctx
  have skip_ := no_helper ok
  rcases forms ok with rfl|rfl|rfl
  all_goals rw [Fuel.count,head,readCall,skip_] <;> first | cases m <;> rfl | simp

private theorem builtin_call (ok : builtin? id_ = some op) (rest : Tokens) :
    expression ctx (.name id_ :: .symbol "(" :: rest) = none := by
  apply drop_expression
  intro k
  have bad : Vive.C.Scalar.Lexer.identifier id_ = false := by
    cases v : Vive.C.Scalar.Lexer.identifier id_
    · rfl
    exfalso
    apply (Operands.identifier_iff.mp v).2.2
    rcases forms ok with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  cases k with
  | zero => rfl
  | succ k =>
    rw [builtin_primary ok,bind_pure]
    rcases forms ok with rfl|rfl|rfl <;> simp [primary,primaryWith,macroType?,bad,guard]

theorem branch_test (h : expression ctx input = some (x,.symbol ")" :: next))
    (j : jump next = some (label,rest)) : branch ctx input = some (.branch x label,rest) := by
  unfold branch
  split
  · split
    · rw [builtin_call (by assumption)] at h
      contradiction
    · rw [h]; simp [j]
  · rw [h]; simp [j]

theorem branch_overflow (op_ : builtin? id_ = some op)
    (a : expression ctx input = some (x,.symbol "," :: args))
    (b : expression ctx args = some (y,.symbol "," :: .symbol "&" :: out))
    (dst : object ctx out = some (where_,.symbol ")" :: .symbol ")" :: next))
    (j : jump next = some (label,rest)) :
    branch ctx (.name id_ :: .symbol "(" :: input) = some (.overflow op x y where_ label,rest) := by
  simp [branch,op_,a,b,dst,j]

theorem action_assign (d : expression ctx input = some (.load dst,.symbol "=" :: rhs))
    (r : expression ctx rhs = some (x,.symbol ";" :: rest)) : action ctx input = some (.assign dst x,rest) := by
  rw [action]
  · simp [action.assign,object,d,r]
  · intro _ eq
    rw [eq,if_call] at d
    contradiction

private theorem primary_tail (t : primary ctx (.name a :: .name b :: ts) = some (x,tail)) :
    tail = .name b :: ts := by
  unfold primary primaryWith at t
  split at t <;> rename_i eq <;> simp at eq <;> try contradiction
  all_goals rw [←eq.2] at t; simp [fields,guard] at t
  all_goals first | exact t.2.symm | (repeat' first | contradiction | exact (Prod.mk.inj (Option.some.inj t)).2.symm | split at t)

theorem two_names (a b : String) (ts : Tokens) : action ctx (.name a :: .name b :: ts) = none := by
  let input := Token.name a :: .name b :: ts
  have base : head (.count (2*input.length)) ctx input = primary ctx input := by
    rw [show 2*input.length = (2*input.length-1)+1 by simp [input]; omega]
    rw [Fuel.count,head] <;> simp [input]
  have expr : expression ctx input = primary ctx input := by
    rw [expression,Fuel.tokens,Fuel.count,Vive.C.Scalar.Parser.read,base]
    cases got : primary ctx input with
    | none => rfl
    | some result =>
      obtain ⟨x,tail⟩ := result
      rw [primary_tail got]
      rfl
  change action ctx input = _
  rw [action]
  · simp only [action.assign,object,expr]
    cases got : primary ctx input with
    | none => rfl
    | some result =>
      obtain ⟨x,tail⟩ := result
      rw [primary_tail got]
      cases x <;> rfl
  · simp [input]

end ViveProofs.Renderer.IntegerSource
