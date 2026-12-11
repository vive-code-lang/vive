-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Width
import ViveProofs.Renderer.Product.Block

/-! The immutable double-width local used between a paired multiply
    and its two word projections. -/
namespace ViveProofs.Renderer.Product.Emission
open Vive.C.Scalar
open Vive.C.Scalar.Parser (Scope constants head expression)
open Vive.Core.Native.ScalarC.Product (captured)
open Operands (Simple Primary Available Outer)

def localScope : Scope := { names := ["product"], product := some "product" }

private theorem identifier : Vive.C.Scalar.Lexer.identifier "product" := by
  rw [Operands.identifier_iff]
  decide

theorem available : Available localScope := by
  intro name_ known
  have distinct : "product" ≠ name_ := by rintro rfl; contradiction
  exact ⟨rfl,by simp [localScope,distinct],by
    have no : ["product"].idxOf? name_ = none := by
      simp [List.idxOf?,List.findIdx?,List.findIdx?.go,distinct,Ne.symm distinct]
    simp [Vive.C.Scalar.Parser.lookup,localScope,no]⟩

private theorem member (rule : WordProduct.field? field captured = some x) :
    Primary [.name "product",.symbol ".",.name field] x localScope := by
  refine ⟨by simp,?_,?_⟩
  · intro id_ eq
    cases Token.name.inj (Option.some.inj eq)
    rfl
  intro n rest fuel _
  cases n with
  | zero => contradiction
  | succ n =>
    change head (.count (n+1)) localScope (.name "product" :: .symbol "." :: .name field :: rest) = _
    rw [Vive.C.Fuel.count,head,Vive.C.Scalar.Parser.primary,Vive.C.Scalar.Parser.primaryWith]
    have slot : Vive.C.Scalar.Parser.lookup localScope "product" = .temp 0 := rfl
    simp only [identifier,slot]
    change (WordProduct.field? field captured).bind _ = _
    rw [rule]; rfl
    all_goals simp

theorem upper : Simple "product.hi" (WordProduct.high captured) localScope :=
  ⟨[.name "product",.symbol ".",.name "hi"],Lexer.tokenize_iff.mp rfl,member rfl⟩

theorem lower : Simple "product.lo" (WordProduct.low captured) localScope :=
  ⟨[.name "product",.symbol ".",.name "lo"],Lexer.tokenize_iff.mp rfl,member rfl⟩

def initial : Tokens :=
  [.name "const",.name "vv_product_words",.name "product",.symbol "=",.name "vv_word_product",.symbol "("]

theorem initializes (l : expression localScope left = some (x,.symbol "," :: right))
    (r : expression localScope right = some (y,.symbol ")" :: .symbol ";" :: rest)) :
    constants {} [] (initial ++ left) =
      some (localScope,[.uwide],[.initializeConst 0 (WordProduct.full x y)],rest) := by
  change (do
    guard (Vive.C.Scalar.Lexer.identifier "product" && !Scope.contains {} "product")
    let (x,.symbol "," :: tail) ← expression localScope left | none
    let (y,.symbol ")" :: .symbol ";" :: ts) ← expression localScope tail | none
    return (localScope,[Vive.C.Scalar.CType.uwide],[Vive.C.Scalar.Action.initializeConst 0 (WordProduct.full x y)],ts)) = _
  rw [identifier,l]
  simp [r,Scope.contains,guard]

end ViveProofs.Renderer.Product.Emission
