-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Operands

namespace Vive.Core.Native.ObjectC.Machine
open Reference
open C.Scalar (CType Expr)
open C.Objects.Machine (ctype)
variable {x : UInt64} {ctx : Scope}

theorem asHalf (fits : x.toNat < 2^32) : (ctype half).convert x.toNat = x.toNat := by
  change (x.toNat : Int) % 2^32 = _
  omega

theorem normalHalf (fits : x.toNat < 2^32) : Normal half x := by
  rw [Normal,asHalf fits,word_cast]

theorem Normal.fitsHalf (h : Normal half x) : x.toNat < 2^32 := by
  have heq := congrArg UInt64.toNat h
  change (((((x.toNat : Int) % (2^32)) % (2^64)).toNat).toUInt64).toNat = _ at heq
  simp at heq
  omega

theorem Store.wordArg (st : Match ctx base m slots c) (slot : readArg slots a = .ok x)
    (expr : ctx.mixedWords.arg a = some t) : Eval ctx c t .u64 x.toNat := by
  cases a with
  | lit n => exact st.arg slot expr
  | reg i =>
    by_cases narrow : ctx.cell half i
    · obtain ⟨v,live,h⟩ := Result.bind_ok slot
      cases v <;> cases h
      simp [Scope.mixedWords,ScalarC.Homes.arg,Scope.mixedAddress,narrow] at expr
      obtain ⟨p,name,end_⟩ := Option.bind_eq_some.mp expr
      cases end_
      obtain ⟨y,carrier,norm,val⟩ := st.number live narrow name
      cases carrier
      rw [asHalf norm.fitsHalf] at val
      unfold Eval at val ⊢
      rw [Expr.eval,val]
      change some (C.Scalar.Number.mk .u64 (CType.u64.convert x.toNat)) = _
      rw [convert_word]
    · apply st.arg slot
      simpa [Scope.mixedWords,ScalarC.Homes.arg,Scope.mixedAddress,Scope.words,narrow] using expr

theorem Store.field (st : Match ctx base m slots c) (target : ctx.destination i l = some p)
    (bound : x ≤ l.maxValue) :
    C.Objects.Machine.put ctx.vars c p x.toNat = some (c.set! i (some (.number x))) ∧
    Match ctx base m (slots.set! i (some (.word x))) (c.set! i (some (.number x))) := by
  unfold Scope.destination at target
  split at target
  · rename_i decl
    split at target <;> try contradiction
    rename_i small
    have fits := Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp bound) small
    have ty := Scope.typeAt decl target
    constructor
    · simp [C.Objects.Machine.put,ty,C.Objects.Machine.converted,asHalf fits,word_cast,st.set target]
    · apply st.updated (Scope.bound target)
      rw [decl.1]
      exact .number .word (normalHalf fits)
  · exact ⟨st.put target x,st.assigned target x⟩

end Vive.Core.Native.ObjectC.Machine
