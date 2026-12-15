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

theorem Store.operand (st : Match ctx base m slots c) (slot : readArg slots a = .ok x)
    (expr : (ctx.mixedWords widen).arg a = some t) :
    ∃ ty, Eval ctx c t ty x.toNat ∧ (widen = true → ty = .u64) := by
  cases a with
  | lit n => exact ⟨.u64,st.arg slot expr,fun _ => rfl⟩
  | reg i =>
    by_cases narrow : ctx.cell half i
    · obtain ⟨v,live,h⟩ := Result.bind_ok slot
      cases v <;> cases h
      simp [Scope.mixedWords,ScalarC.Homes.arg,Scope.mixedAddress,if_pos narrow,narrow] at expr
      obtain ⟨p,name,end_⟩ := Option.bind_eq_some.mp expr
      cases end_
      obtain ⟨y,carrier,norm,val⟩ := st.number live narrow name
      cases carrier
      rw [asHalf norm.fitsHalf] at val
      cases widen
      · exact ⟨.u32,val,Bool.noConfusion⟩
      refine ⟨.u64,?_,fun _ => rfl⟩
      unfold Eval at val ⊢
      simp only [if_true]
      rw [Expr.eval,val]
      change some (C.Scalar.Number.mk .u64 (CType.u64.convert x.toNat)) = _
      rw [convert_word]
    · refine ⟨.u64,st.arg slot ?_,fun _ => rfl⟩
      simpa [Scope.mixedWords,ScalarC.Homes.arg,Scope.mixedAddress,Scope.words,narrow] using expr

theorem Store.wordArg (st : Match ctx base m slots c) (slot : readArg slots a = .ok x)
    (expr : ctx.mixedWords.arg a = some t) : Eval ctx c t .u64 x.toNat := by
  obtain ⟨_,val,kind⟩ := st.operand slot expr
  exact kind rfl ▸ val

theorem Store.assign32 (st : Match ctx base m slots c) (decl : ctx.cell half i)
    (target : ctx.home i = some p) (fits : x.toNat < 2^32) :
    C.Objects.Machine.put ctx.vars c p x.toNat = some (c.set! i (some (.number x))) ∧
    Match ctx base m (slots.set! i (some (.word x))) (c.set! i (some (.number x))) := by
  have ty := Scope.typeAt decl target
  constructor
  · simp [C.Objects.Machine.put,ty,C.Objects.Machine.converted,asHalf fits,word_cast,st.set target]
  · apply st.updated (Scope.bound target)
    rw [decl.1]
    exact .number .word (normalHalf fits)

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
    exact st.assign32 decl target fits
  · exact ⟨st.put target x,st.assigned target x⟩

end Vive.Core.Native.ObjectC.Machine
