-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Primary

/-! Read the complete generated lvalue or word operand as the
    corresponding scalar expression, including each member path. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (Place Expr)
open Vive.C.Scalar.Parser (expression object parseExpr parsePlace)

open Vive.C.Scalar.Parser (Scope)
variable {scope : Scope}

def Outer (scope : Scope) (name : String) :=
  scope.tables.lookup name = none ∧ scope.product ≠ some name ∧ Vive.C.Scalar.Parser.lookup scope name = .outer (.name name)

def Available (scope : Scope) := ∀ s, numbered? s → Outer scope s

theorem Outer.empty : Outer {} name_ := ⟨rfl,by simp,rfl⟩

theorem Uses.map {p q : String → Prop} (mapped : ∀ s, p s → q s) (x : WordCode src ts expr) :
    Uses p expr → Uses q expr := by
  cases x <;> first | exact id | exact mapped _

theorem ObjectCode.notType (o : ObjectCode s ts p) : NoCast ts := by
  induction o with
  | name h => exact no_cast h
  | indirect | group => exact nonType _
  | field o _ ih => exact ih.append o.atom.nonempty

theorem ObjectCode.scoped (o : ObjectCode s ts p) (vis : Outer scope (root p)) : Receives ts (.load (.outer p)) scope := by
  induction o with
  | @name id name_ =>
    change Outer scope id at vis
    intro n tail fuel guard_
    cases n with
    | zero => simp at fuel
    | succ _ =>
      change Vive.C.Scalar.Parser.head (.count (_+1)) scope (.name id :: tail) = _
      rw [scoped_name name_ guard_ vis.1 vis.2.1,vis.2.2]
  | indirect o ih => exact (Receives.primary (ih vis) o.atom.nonempty o.notType).indirect.receives
  | group o ih => exact (Receives.primary (ih vis) o.atom.nonempty o.notType).receives
  | field o member ih => exact Receives.member (ih vis) member

theorem ObjectCode.receives (o : ObjectCode s ts p) : Receives ts (.load (.outer p)) := o.scoped Outer.empty

theorem ObjectCode.inScope (o : ObjectCode s ts p) (vis : Outer scope (root p)) : Primary ts (.load (.outer p)) scope :=
  Receives.primary (o.scoped vis) o.atom.nonempty o.notType

theorem ObjectCode.primary (o : ObjectCode s ts p) : Primary ts (.load (.outer p)) :=
  Receives.primary o.receives o.atom.nonempty o.notType

theorem WordCode.inScope (o : WordCode s ts x) (vis : Uses (Outer scope) x) : Primary ts x scope := by
  cases o with
  | load o => exact o.inScope vis
  | widen o =>
    have widened := (o.inScope vis).convert (show Vive.C.Scalar.CType.parse? "uint64_t" = some .u64 from rfl)
    exact Receives.primary widened.receives (by simp) (nonType _)
  | constant n =>
    refine ⟨by simp,?_,?_⟩
    · intro name_ hit
      cases Token.name.inj (Option.some.inj hit)
      rfl
    intro k tail fuel next
    cases k with
    | zero => contradiction
    | succ k => exact (constant_head n k tail).trans (fields_end next.2)

theorem WordCode.primary (o : WordCode s ts x) : Primary ts x :=
  o.inScope (by cases o <;> first | exact Outer.empty | trivial)

theorem ObjectCode.result (o : ObjectCode s ts p) (after : NoPostfix tail) (end_ : Stop 1 tail) :
    object {} (ts++tail) = some (.outer p,tail) := by
  unfold object
  rw [o.primary.expression after end_]
  rfl

/-- Read the appended field as part of the object while leaving
    the opening bracket of an array subscript to the caller. -/
theorem ObjectCode.project (o : ObjectCode s ts p) (leaf : Valid name_)
    (after : Closed tail) (end_ : Stop 1 tail) :
    object {} (ts ++ .symbol "." :: .name name_ :: tail) = some (.outer (.field p name_),tail) := by
  let total := 2 * (ts ++ .symbol "." :: .name name_ :: tail).length
  have positive : total > 0 := by simp [total]; omega
  have outer := o.receives (n := total) (rest := .symbol "." :: .name name_ :: tail)
    (by simp [total]; omega) (by simp [Standalone])
  rw [member leaf,fields_end after] at outer
  unfold object expression Vive.C.Fuel.tokens
  rw [read_head outer,show total = (total-1)+1 by omega,suffixed end_]
  rfl

theorem ObjectCode.parse (o : ObjectCode s ts p) : parsePlace s = some p := by
  simp only [parsePlace,parseExpr,Lexer.tokenize_iff.mpr o.atom.lexed,Option.bind_eq_bind,Option.some_bind,
    o.primary.complete]
  rfl

theorem WordCode.parse (o : WordCode s ts x) : parseExpr s = some x := by
  simp only [parseExpr,Lexer.tokenize_iff.mpr o.atom.lexed,Option.bind_eq_bind,Option.some_bind,o.primary.complete]
  rfl

theorem place_iff (e : Vive.Core.Native.Emitter) (i : Nat) :
    parsePlace (e.place i) = some p ↔ ∃ tokens, ObjectCode (e.place i) tokens p := by
  constructor
  · intro got
    obtain ⟨ts,addr,h⟩ := place e i
    rw [h.parse] at got
    cases Option.some.inj got
    exact ⟨ts,h⟩
  · rintro ⟨_,h⟩; exact h.parse

theorem arg_iff (e : Vive.Core.Native.Emitter) (a : Vive.Core.Arg) :
    parseExpr (e.arg a) = some expr ↔ ∃ tokens, WordCode (e.arg a) tokens expr := by
  constructor
  · intro got
    obtain ⟨ts,addr,h⟩ := arg e a
    rw [h.parse] at got
    cases Option.some.inj got
    exact ⟨ts,h⟩
  · rintro ⟨_,h⟩; exact h.parse

end ViveProofs.Renderer.Operands
