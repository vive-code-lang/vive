-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Reader

/-! Composition of primary expressions within the actual
    precedence reader, under its source-length recursion budget. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (Expr Place CType)
open Vive.C.Scalar.Parser (head fields Scope)

def NoPostfix (tail : Tokens) := Standalone tail ∧ Closed tail

theorem closing (rest : Tokens) : NoPostfix (.symbol ")" :: rest) := by simp [NoPostfix,Standalone,Closed]

theorem nonType (s : String) : NoCast (.symbol s :: ts) := by simp [NoCast]

structure Primary (ts : Tokens) (term : Expr) (scope : Scope := {}) : Prop where
  nonempty : ts ≠ []
  notCast : NoCast ts
  take : ∀ {n rest}, 2*ts.length ≤ n → NoPostfix rest → head (.count n) scope (ts++rest) = some (term,rest)

def Receives (ts : Tokens) (term : Expr) (scope : Scope := {}) :=
  ∀ {n rest}, 2*ts.length ≤ n → Standalone rest → head (.count n) scope (ts++rest) = fields term rest

variable {scope : Scope}

theorem Receives.primary (h : Receives ts x scope) (live : ts ≠ []) (start : NoCast ts) : Primary ts x scope :=
  ⟨live,start,fun n tail => (h n tail.1).trans (fields_end tail.2)⟩

theorem Primary.read (h : Primary ts x scope) (room : 2*ts.length < n) (after : NoPostfix tail) (end_ : Stop p tail) :
    Vive.C.Scalar.Parser.read (.count n) scope p (ts++tail) = some (x,tail) := by
  have positive := List.length_pos_iff.mpr h.nonempty
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [read_head (h.take (n := k+1) (by omega) after),suffixed end_]

theorem Primary.expression (h : Primary ts x scope) (after : NoPostfix tail) (end_ : Stop 1 tail) :
    Vive.C.Scalar.Parser.expression scope (ts ++ tail) = some (x,tail) := by
  exact h.read (by simp; omega) after end_

theorem Primary.complete (h : Primary ts x scope) : Vive.C.Scalar.Parser.expression scope ts = some (x,[]) := by
  simpa using h.expression (tail := []) (by simp [NoPostfix,Standalone,Closed]) rfl

def Nested (ts : Tokens) (x : Expr) (scope : Scope := {}) :=
  ∀ {n rest}, 2*ts.length < n → Vive.C.Scalar.Parser.read (.count n) scope 1 (ts ++ .symbol ")" :: rest) = some (x,.symbol ")" :: rest)

theorem inside (nonempty : ts ≠ []) (start : NoCast ts) (body : Nested ts x scope) :
    Receives (.symbol "(" :: ts ++ [.symbol ")"]) x scope := by
  intro n rest budget _
  simp only [List.length_append,List.length_cons,List.length_nil] at budget
  cases n with
  | zero => omega
  | succ k =>
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact paren (start.append nonempty) (body (by omega))

theorem Primary.receives (h : Primary ts x scope) : Receives (.symbol "(" :: ts ++ [.symbol ")"]) x scope :=
  inside h.nonempty h.notCast (fun room => h.read room (closing _) rfl)

theorem Primary.indirect (h : Primary ts (.load (.outer x)) scope) :
    Primary (.symbol "*" :: ts) (.load (.outer (.deref x))) scope := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_cons] at room
  cases n with
  | zero => omega
  | succ k => exact star (h.take (by omega) after)

theorem Primary.convert (h : Primary ts x scope) (type_ : CType.parse? name_ = some ty) :
    Primary ([.symbol "(",.name name_,.symbol ")"] ++ ts) (.cast ty x) scope := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_append,List.length_cons,List.length_nil] at room
  cases n with
  | zero => omega
  | succ k => exact cast type_ (h.take (by omega) after)

theorem Primary.not (h : Primary ts x scope) : Primary (.symbol "!" :: ts) (.unary .logicalNot x) scope := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_cons] at room
  cases n with
  | zero => omega
  | succ k => exact negate (h.take (by omega) after)

theorem Receives.member (h : Receives ts (.load (.outer x)) scope) (id_ : Valid name_) :
    Receives (ts ++ [.symbol ".",.name name_]) (.load (.outer (.field x name_))) scope := by
  intro n rest room _
  rw [List.append_assoc]
  have next : Standalone ([.symbol ".",.name name_] ++ rest) := by simp [Standalone]
  rw [h (by rw [List.length_append] at room; omega) next]
  exact Operands.member id_

theorem Primary.minus (h : Primary ts x scope) : Primary (.symbol "-" :: ts) (.unary .negate x) scope := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_cons] at room
  cases n with
  | zero => omega
  | succ k => exact negative (h.take (by omega) after)

theorem numeral (ok : i < 2^31) : Primary [.number i] (.literal .int i) scope := by
  refine ⟨by simp,by simp [NoCast],?_⟩
  intro n rest room after
  cases n with
  | zero => contradiction
  | succ k => exact (number_head ok).trans (fields_end after.2)

theorem named (valid : Valid id_) (free : scope.tables.lookup id_ = none) (scalar : scope.product ≠ some id_) :
    Primary [.name id_] (.load (Vive.C.Scalar.Parser.lookup scope id_)) scope := by
  refine ⟨by simp,no_cast valid,?_⟩
  intro n rest room after
  cases n with
  | zero => contradiction
  | succ k => exact (scoped_name valid after.1 free scalar).trans (fields_end after.2)

end ViveProofs.Renderer.Operands
