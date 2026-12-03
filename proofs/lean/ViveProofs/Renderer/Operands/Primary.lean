-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Reader

/-! Composition of primary expressions within the actual
    precedence reader, under its source-length recursion budget. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (Expr Place CType)
open Vive.C.Scalar.Parser (head fields)

def NoPostfix (tail : Tokens) := Standalone tail ∧ Closed tail

theorem closing (rest : Tokens) : NoPostfix (.symbol ")" :: rest) := by simp [NoPostfix,Standalone,Closed]

theorem nonType (s : String) : NoCast (.symbol s :: ts) := by simp [NoCast]

structure Primary (ts : Tokens) (term : Expr) : Prop where
  nonempty : ts ≠ []
  notCast : NoCast ts
  take : ∀ {n rest}, 2*ts.length ≤ n → NoPostfix rest → head n {} (ts++rest) = some (term,rest)

def Receives (ts : Tokens) (term : Expr) :=
  ∀ {n rest}, 2*ts.length ≤ n → Standalone rest → head n {} (ts++rest) = fields term rest

theorem Receives.primary (h : Receives ts x) (live : ts ≠ []) (start : NoCast ts) : Primary ts x :=
  ⟨live,start,fun n tail => (h n tail.1).trans (fields_end tail.2)⟩

theorem Primary.read (h : Primary ts x) (room : 2*ts.length < n) (after : NoPostfix tail) (end_ : Stop p tail) :
    Vive.C.Scalar.Parser.read n {} p (ts++tail) = some (x,tail) := by
  have positive := List.length_pos_iff.mpr h.nonempty
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [read_head (h.take (n := k+1) (by omega) after),suffixed end_]

theorem Primary.expression (h : Primary ts x) (after : NoPostfix tail) (end_ : Stop 1 tail) :
    Vive.C.Scalar.Parser.expression {} (ts ++ tail) = some (x,tail) := by
  exact h.read (by simp; omega) after end_

theorem Primary.complete (h : Primary ts x) : Vive.C.Scalar.Parser.expression {} ts = some (x,[]) := by
  simpa using h.expression (tail := []) (by simp [NoPostfix,Standalone,Closed]) rfl

def Nested (ts : Tokens) (x : Expr) :=
  ∀ {n rest}, 2*ts.length < n → Vive.C.Scalar.Parser.read n {} 1 (ts ++ .symbol ")" :: rest) = some (x,.symbol ")" :: rest)

theorem inside (nonempty : ts ≠ []) (start : NoCast ts) (body : Nested ts x) :
    Receives (.symbol "(" :: ts ++ [.symbol ")"]) x := by
  intro n rest budget _
  simp only [List.length_append,List.length_cons,List.length_nil] at budget
  cases n with
  | zero => omega
  | succ k =>
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact paren (start.append nonempty) (body (by omega))

theorem Primary.receives (h : Primary ts x) : Receives (.symbol "(" :: ts ++ [.symbol ")"]) x :=
  inside h.nonempty h.notCast (fun room => h.read room (closing _) rfl)

theorem Primary.indirect (h : Primary ts (.load (.outer x))) :
    Primary (.symbol "*" :: ts) (.load (.outer (.deref x))) := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_cons] at room
  cases n with
  | zero => omega
  | succ k => exact star (h.take (by omega) after)

theorem Primary.convert (h : Primary ts x) (type_ : CType.parse? name_ = some ty) :
    Primary ([.symbol "(",.name name_,.symbol ")"] ++ ts) (.cast ty x) := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_append,List.length_cons,List.length_nil] at room
  cases n with
  | zero => omega
  | succ k => exact cast type_ (h.take (by omega) after)

theorem Primary.not (h : Primary ts x) : Primary (.symbol "!" :: ts) (.unary .logicalNot x) := by
  refine ⟨by simp,nonType _,?_⟩
  intro n rest room after
  simp only [List.length_cons] at room
  cases n with
  | zero => omega
  | succ k => exact negate (h.take (by omega) after)

theorem Receives.member (h : Receives ts (.load (.outer x))) (id_ : Valid name_) :
    Receives (ts ++ [.symbol ".",.name name_]) (.load (.outer (.field x name_))) := by
  intro n rest room _
  rw [List.append_assoc]
  have next : Standalone ([.symbol ".",.name name_] ++ rest) := by simp [Standalone]
  rw [h (by rw [List.length_append] at room; omega) next]
  exact Operands.member id_

end ViveProofs.Renderer.Operands
