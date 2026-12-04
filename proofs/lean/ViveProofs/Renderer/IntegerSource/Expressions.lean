-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands
import ViveProofs.Renderer.Compute

/-! Expression readback for checked integer plans, from arbitrary
    physical operands to the scoped temporary and refinement bounds. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Operands (Simple Phrase)
open Vive.C.Scalar (CType Expr)
open Vive.C.Scalar.Parser (Scope)

theorem type_name (r : IntRep) : Lexer.Lexed r.ctype [.name r.ctype] := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> exact Lexer.tokenize_iff.mp rfl

theorem type_checked (r : IntRep) : CType.parse? r.ctype = some (.fixed r) := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> rfl

def scope : Scope := {names := ["value"]}

theorem available : Operands.Available scope := by
  intro s ok
  have ne : "value" ≠ s := by rintro rfl; contradiction
  refine ⟨rfl,by simp [scope],?_⟩
  simp [Vive.C.Scalar.Parser.lookup,scope,List.idxOf?,ne]

theorem valid : Operands.Valid "value" :=
  ⟨by simp [Grammar.Lexical.Name,Grammar.Lexical.Initial,Grammar.Lexical.Subsequent,String.toList] <;> decide,
   Operands.identifier_iff.mpr (by decide)⟩

theorem temp : Simple "value" (.load (.temp 0)) scope := Simple.name (scope := scope) valid rfl (by simp [scope])

variable {ctx : Scope}

theorem promoted (a : Simple s x ctx) : Simple ("(uint64_t)" ++ s) (.cast .u64 x) ctx :=
  a.convert (type_ := "uint64_t") (Lexer.tokenize_iff.mp rfl) rfl

theorem wide (a : Simple s x scope) : Simple ("(__int128)(" ++ s ++ ")") (.cast .wide x) scope := by
  simpa only [String.append_assoc] using a.group.convert (type_ := "__int128") (Lexer.tokenize_iff.mp rfl) rfl

theorem casted (r : IntRep) (a : Simple s x ctx) : Simple (Native.Integer.cast r s) (.cast (.fixed r) x) ctx := by
  simpa only [Native.Integer.cast,String.append_assoc] using (a.group.convert (type_name r) (type_checked r)).group

theorem literal (n : Int) : Simple (Native.Integer.constant n) (Native.ScalarC.constant n) ctx := by
  unfold Native.Integer.constant Native.ScalarC.constant
  split
  · have eq : ((-n-1).toNat : Int) = -n-1 := by omega
    have neg := Simple.negated (scope := ctx) (-n-1).toNat
    rw [eq] at neg
    simpa only [String.append_assoc] using (neg.binary .one "-" 10 (.binary .sub)).group (by decide)
  · have eq : (n.toNat : Int) = n := by omega
    have pos := Simple.natural (scope := ctx) n.toNat
    rw [eq] at pos
    exact pos

theorem count (b : Simple sb y ctx) (mask : Nat) (bound : mask < 2^31) :
    Simple (Native.Integer.shiftCount mask sb) (Native.ScalarC.count mask y) ctx := by
  simpa only [Native.Integer.shiftCount,Native.ScalarC.count,String.append_assoc] using
    ((promoted b).binary (.number bound) "&" 6 (.binary .band)).group (by decide)

theorem right (a : Simple sa x ctx) (b : Simple sb y ctx) (mask : Nat) (bound : mask < 2^31) :
    Simple (Native.Integer.shiftRight mask sa sb) (.binary .shr x (Native.ScalarC.count mask y)) ctx := by
  simpa only [Native.Integer.shiftRight,String.append_assoc] using
    (a.binary (count b mask bound) ">>" 9 (.binary .shr)).group (by decide)

theorem divide (a : Simple sa x ctx) (b : Simple sb y ctx) :
    Simple (Native.Integer.quotient sa sb) (.binary .div x y) ctx := by
  simpa only [Native.Integer.quotient,String.append_assoc] using (a.binary b "/" 11 (.binary .div)).group (by decide)

theorem modulo (a : Simple sa x ctx) (b : Simple sb y ctx) :
    Simple (Native.Integer.remainder false sa sb) (.binary .rem x y) ctx := by
  simp only [Native.Integer.remainder,Bool.false_eq_true,↓reduceIte]
  simpa only [String.append_assoc] using (a.binary b "%" 11 (.binary .rem)).group (by decide)

theorem signed_modulo (a : Simple sa x ctx) (b : Simple sb y ctx) :
    Simple (Native.Integer.remainder true sa sb)
      (.cond (.binary .eq y Native.ScalarC.minusOne) (.literal .int 0) (.binary .rem x y)) ctx := by
  have test := b.binary .negOne "==" 7 (.binary .eq)
  have rem_ := a.binary b "%" 11 (.binary .rem)
  simpa only [Native.Integer.remainder,↓reduceIte,Native.ScalarC.minusOne,String.append_assoc] using
    test.ternary (Simple.zero.power 1) rem_ (by decide) (by decide) (by decide)

theorem operand (a : Simple sa x ctx) (b : Simple sb y ctx) (bound : ValidOperand o) :
    Simple (o.render sa sb) (Native.ScalarC.operand o x y) ctx := by
  cases o with
  | left => exact a
  | right => exact b
  | zero => exact Simple.zero
  | scale m =>
    change m < 64 at bound
    have one : Simple "UINT64_C(1)" (.literal .u64 1) ctx := Simple.natural 1
    simpa only [Native.Integer.Operand.render,Native.ScalarC.operand,String.append_assoc] using
      (one.binary (count b m (by omega)) "<<" 9 (.binary .shl)).group (by decide)

end ViveProofs.Renderer.IntegerSource
