-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient
import ViveProofs.Parser.Ambient.Symbols

/-! The primitive operation set. Half-bit casts have a binary32
    endpoint; width changes cross from one precision to the other.
    The direct sqrt and rint instructions have their own tags. -/
namespace ViveProofs.Parser.Ambient
open Vive.Core (AmbientOp)
open Vive.IEEE (Precision integerMath unaryMath binaryMath)

inductive Primitive : Precision → String → AmbientOp → Prop
  | fromU32 : Primitive p "from_u32" (.fromU32 p)
  | fromI32 : Primitive p "from_i32" (.fromI32 p)
  | fromU64 : Primitive p "from_u64" (.fromU64 p)
  | fromI64 : Primitive p "from_i64" (.fromI64 p)
  | toSingle : Primitive .binary32 "from_f64" (.convert .binary64 .binary32)
  | toDouble : Primitive .binary64 "from_f32" (.convert .binary32 .binary64)
  | fromHalf : Primitive .binary32 "from_f16_bits" (.fromBinary16Bits .strict)
  | fromHalfInline : Primitive .binary32 "native_from_f16_bits" (.fromBinary16Bits .driverInline)
  | toHalf : Primitive .binary32 "to_f16_bits" (.toBinary16Bits .strict)
  | toHalfInline : Primitive .binary32 "native_to_f16_bits" (.toBinary16Bits .driverInline)
  | add : Primitive p "add" (.binary p .add)
  | sub : Primitive p "sub" (.binary p .sub)
  | mul : Primitive p "mul" (.binary p .mul)
  | div : Primitive p "div" (.binary p .div)
  | mulAdd : Primitive p "mul_add" (.expression p (.binary .add (.binary .mul (.input 0) (.input 1)) (.input 2)))
  | maxFirst : Primitive p "max_first" (.expression p (.select .lt (.input 0) (.input 1) (.input 1) (.input 0)))
  | minFirst : Primitive p "min_first" (.expression p (.select .lt (.input 1) (.input 0) (.input 1) (.input 0)))
  | lt : Primitive p "lt" (.compare p .lt)
  | le : Primitive p "le" (.compare p .le)
  | gt : Primitive p "gt" (.compare p .gt)
  | ge : Primitive p "ge" (.compare p .ge)
  | eq : Primitive p "eq" (.compare p .eq)
  | ne : Primitive p "ne" (.compare p .ne)
  | sqrt : Primitive p "sqrt" (.sqrt p)
  | fma : Primitive p "fma" (.fma p)
  | rint : Primitive p "rint" (.rint p)
  | truncU32 : Primitive p "trunc_u32" (.truncU32 p)
  | truncI32 : Primitive p "trunc_i32" (.truncI32 p)
  | truncU64 : Primitive p "trunc_u64" (.truncU64 p)
  | truncI64 : Primitive p "trunc_i64" (.truncI64 p)
  | integer (i : Fin integerMath.size) :
      Primitive p integerMath[i] (.expressionCall p (.mathInteger i (.input 0)) .nativeCall)
  | unary (i : Fin unaryMath.size) (a : unaryMath[i] ≠ "sqrt") (b : unaryMath[i] ≠ "rint") :
      Primitive p unaryMath[i] (.expression p (.math1 i (.input 0)))
  | binary (i : Fin binaryMath.size) :
      Primitive p binaryMath[i] (.expression p (.math2 i (.input 0) (.input 1)))

set_option maxRecDepth 8192 in
private theorem integer_table (p : Precision) :
    ∀ i : Fin integerMath.size, AmbientOp.primitive? p integerMath[i] =
      some (.expressionCall p (.mathInteger i (.input 0)) .nativeCall) := by
  repeat first | exact fun i => Fin.elim0 i | apply Fin.cases <;> try rfl

set_option maxRecDepth 8192 in
private theorem binary_table (p : Precision) :
    ∀ i : Fin binaryMath.size, AmbientOp.primitive? p binaryMath[i] =
      some (.expression p (.math2 i (.input 0) (.input 1))) := by
  repeat first | exact fun i => Fin.elim0 i | apply Fin.cases <;> try rfl

set_option maxRecDepth 8192 in
private theorem unary_table (p : Precision) :
    ∀ i : Fin unaryMath.size, unaryMath[i] ≠ "sqrt" → unaryMath[i] ≠ "rint" →
      AmbientOp.primitive? p unaryMath[i] = some (.expression p (.math1 i (.input 0))) := by
  repeat first
    | exact fun i => Fin.elim0 i
    | apply Fin.cases
      · intro a b
        first | rfl | exact False.elim (a rfl) | exact False.elim (b rfl)

theorem Primitive.read (h : Primitive p name op) : AmbientOp.primitive? p name = some op := by
  cases h <;> try rfl
  case integer i => exact integer_table p i
  case unary i a b => exact unary_table p i a b
  case binary i => exact binary_table p i

theorem primitive (h : AmbientOp.primitive? p name = some op) : Primitive p name op := by
  unfold AmbientOp.primitive? at h
  split at h
  all_goals first
    | cases h; constructor
    | cases p <;> cases h <;> constructor
    | skip
  split at h <;> try contradiction
  all_goals rename_i hit
  all_goals have named := recognized hit
  all_goals simp only [Vive.IEEE.Builtin.spelling] at named
  all_goals subst name
  all_goals first
    | cases h; constructor <;> assumption
    | cases ‹Precision› <;> cases p <;> cases h <;> constructor

theorem primitive_iff : AmbientOp.primitive? p name = some op ↔ Primitive p name op :=
  ⟨primitive,Primitive.read⟩

end ViveProofs.Parser.Ambient
