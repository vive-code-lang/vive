-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Unsigned
import ViveProofs.Renderer.Operands.Composites
import Vive.Core.Native.ScalarC.Emission

/-! Every emitted operand reparses in the native scalar C
    verifier. The resulting tree uses its declared physical home. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar.Parser (parseExpr parsePlace)
open Vive.Core.Native (Emitter)
open Vive.Core.Native.ScalarC (Homes homes)

theorem place_present (e : Emitter) (i : Nat) :
    ∃ ts p, ObjectCode (e.place i) ts p ∧ (homes e).place i = some p := by
  obtain ⟨xs,obj,h⟩ := place e i
  exact ⟨xs,obj,h,h.parse⟩

/-- Widening, literals and physical addressing agree with the
    homes recovered by the target's instruction verifier. -/
theorem parsed_arg (e : Emitter) (a : Vive.Core.Arg) : parseExpr (e.arg a) = (homes e).arg a := by
  cases a with
  | lit n => exact (WordCode.constant n.toNat).parse
  | reg i =>
    obtain ⟨_,p,obj⟩ := place e i
    simp only [Homes.arg,homes,obj.parse,Emitter.arg,Vive.C.word,Option.bind_eq_bind,Option.some_bind]
    split
    · exact (WordCode.widen obj).parse
    · exact (WordCode.load obj).parse

theorem arg_present (e : Emitter) (a : Vive.Core.Arg) :
    ∃ ts x, WordCode (e.arg a) ts x ∧ (homes e).arg a = some x := by
  obtain ⟨ts,x,ok⟩ := arg e a
  exact ⟨ts,x,ok,(parsed_arg e a).symm.trans ok.parse⟩

theorem operands (e : Emitter) (x y : Vive.Core.Arg) (dst : Nat) :
    ∃ actual, (homes e).operands x y dst = some actual ∧
      parseExpr (e.arg x) = some actual.left ∧ parseExpr (e.arg y) = some actual.right ∧
      parsePlace (e.place dst) = some actual.dst := by
  obtain ⟨_,left,a,parsedA⟩ := arg_present e x
  obtain ⟨_,right,b,parsedB⟩ := arg_present e y
  obtain ⟨_,place_,slot,parsedDst⟩ := place_present e dst
  exact ⟨⟨left,right,place_⟩,by simp [Homes.operands,parsedA,parsedB,parsedDst],a.parse,b.parse,slot.parse⟩

theorem local_place (e : Emitter) (i : Nat) (h : Available scope) :
    ∃ p, (homes e).place i = some p ∧ Simple (e.place i) (.load (.outer p)) scope := by
  obtain ⟨ts,p,o,home⟩ := place_issued e i
  exact ⟨_,o.parse,ts,o.atom.lexed,o.inScope (h _ home)⟩

theorem local_arg (e : Emitter) (a : Vive.Core.Arg) (h : Available scope) :
    ∃ x, (homes e).arg a = some x ∧ Simple (e.arg a) x scope := by
  obtain ⟨ts,x,o,home⟩ := arg_issued e a
  exact ⟨_,(parsed_arg e a).symm.trans o.parse,ts,o.atom.lexed,o.inScope (Uses.map h o home)⟩

theorem local_operands (e : Emitter) (x y : Vive.Core.Arg) (dst : Nat) (h : Available scope) :
    ∃ actual, (homes e).operands x y dst = some actual ∧
      Simple (e.arg x) actual.left scope ∧ Simple (e.arg y) actual.right scope ∧
      Simple (e.place dst) (.load (.outer actual.dst)) scope := by
  obtain ⟨left,a,lex⟩ := local_arg e x h
  obtain ⟨right,b,rey⟩ := local_arg e y h
  obtain ⟨loc,d,text⟩ := local_place e dst h
  exact ⟨⟨left,right,loc⟩,by simp [Homes.operands,a,b,d],lex,rey,text⟩

end ViveProofs.Renderer.Operands
