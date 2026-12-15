-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Width.Selection

/-! Reparse each issued width specialization. -/
namespace ViveProofs.Renderer.Words.Width
open Vive.Core Native
open Vive.C.Scalar (Expr Fragment)
open ScalarC.Workers (small)
open Renderer.Statement (plain)
open Renderer.Operands (Simple Phrase WordCode)
open IntegerSource (Code Captured)
open Readback (Prefix)
variable {e : Emitter} {pc dst yes no : Nat} {x y : Arg} {f : Bin}

def Form.operand : Form → Emitter → Arg → String
  | .scalar | .product | .bounded => Emitter.arg
  | .literal _ | .truncated => raw

private theorem plain_operand (a : Arg) (e : Emitter) :
    ∃ x, Simple (e.arg a) x ∧ (ScalarC.homes e).arg a = some x := by
  obtain ⟨_,x,h,link⟩ := Renderer.Operands.arg_present e a
  exact ⟨x,h.simple,link⟩

private theorem raw_operand (a : Arg) (e : Emitter) :
    ∃ x, Simple (raw e a) x ∧ (Form.truncated.homes e).arg a = some x := by
  cases a with
  | lit n => exact ⟨_,(WordCode.constant n.toNat).simple,rfl⟩
  | reg i =>
    obtain ⟨_,_,h,link⟩ := Renderer.Operands.place_present e i
    refine ⟨_,(WordCode.load h).simple,?_⟩
    simp [Form.homes,ScalarC.Homes.arg,link]

theorem Form.arg (v : Form) (e : Emitter) (a : Arg) :
    ∃ x, Simple (v.operand e a) x ∧ (v.homes e).arg a = some x := by
  cases v <;> first | exact plain_operand a e | exact raw_operand a e

theorem narrow (a : Simple s t) : Simple (cut s) (small t) := by
  have lex : Lexer.Lexed "uint32_t" [.name "uint32_t"] := Lexer.tokenize_iff.mp rfl
  have cast := a.group.convert lex (ty := .u32) rfl
  simp only [String.append_assoc,cut] at cast ⊢
  exact cast

theorem Form.read (v : Form) (prefix_ : Prefix e.helperPrefix)
    (a : Simple (v.operand e x) left) (b : Simple (v.operand e y) right) (f : Bin) :
    ∃ n, 1 ≤ n ∧ Phrase n (v.spelling e f x y) (v.term f left right) := by
  cases v with
  | scalar => exact ⟨_,Readback.positive f,Readback.binary a b prefix_ f⟩
  | product => exact ⟨1,by decide,(Readback.productWord false a b).power 1⟩
  | truncated => exact ⟨_,Readback.positive f,Readback.binary (narrow a) (narrow b) prefix_ f⟩
  | bounded => exact ⟨9,by decide,(narrow a).binary (narrow b) ">>" 9 (.binary .shr)⟩
  | literal k =>
    simp only [Form.spelling,Form.term,ScalarC.Workers.shift32]
    split
    · rename_i fits
      have amt := Simple.number (scope := {}) (n := k.toNat % 64) (by omega)
      exact ⟨9,by decide,(narrow a).binary amt ">>" 9 (.binary .shr)⟩
    · exact ⟨1,by decide,(Simple.natural 0).power _⟩

def Form.fragment (v : Form) (f : Bin) (args : ScalarC.Operands) (yes : Nat) : Fragment :=
  ⟨[],[.assign (.outer args.dst) (v.term f args.left args.right)],Vive.C.label yes⟩

theorem Form.place (v : Form) (e : Emitter) : (v.homes e).place = (ScalarC.homes e).place := by cases v <;> rfl

theorem Form.captures (v : Form) (prefix_ : Prefix e.helperPrefix) :
    ∃ args, (v.homes e).operands x y dst = some args ∧
      ∀ uses, Captured (plain uses (v.statement e f dst x y yes)) (v.fragment f args yes) := by
  obtain ⟨a,ax,readX⟩ := v.arg e x
  obtain ⟨b,by_,readY⟩ := v.arg e y
  obtain ⟨_,out,code,loc⟩ := Renderer.Operands.place_present e dst
  refine ⟨⟨a,b,out⟩,by simp [ScalarC.Homes.operands,readX,readY,Form.place,loc],?_⟩
  intro uses
  obtain ⟨_,high,rhs⟩ := v.read prefix_ ax by_ f
  exact Emission.read_line code.simple rhs high yes

end ViveProofs.Renderer.Words.Width
