-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Finite.Model
import Vive.Core.IR.Integer.Encoding

/-! Masking off the sign makes the checked cast and signed comparison
    exact. The rounding bias is the one used by the scalar worker. -/
namespace ViveProofs.Libraries.Authored.Numbers.Rows.Finite
open Vive.Core

def odd (x : UInt64) := (x &&& 0x10000) >>> 16
def biased (x : UInt64) := (x + 0x7fff + odd x) &&& 0xffffffff

theorem rounded (x : UInt64) : biased x >>> 16 = (raw x).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have fit : raw x < 2^64 := by unfold raw; omega
  rw [UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  exact Arithmetic.BFloat16.biased_eval (env:=fun _ => x) (.input 0)

theorem masked (x : UInt64) : x &&& 0x7fffffff = (magnitude x).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,show (0x7fffffff:UInt64).toNat = 2^31-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,UInt64.toNat_ofNat']
  change _ = (x.toNat % 2^32 % 2^31) % 2^64
  omega

def signed : IntDomain := .full ⟨true,.u32⟩
def setMax : IntOp := ⟨.set,signed.rep,signed⟩
def cast : IntOp := ⟨.cast,IntDomain.word.rep,signed⟩
def lt : IntOp := ⟨.lt,signed.rep,.word⟩

private theorem asWord (n : Nat) : intWord n = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have h := intWord_mod n
  rw [UInt64.toNat_ofNat']
  omega
variable {n m : Nat}
private theorem fits (h : n < 2^31) : signed.lo ≤ (n:Int) ∧ (n:Int) ≤ signed.hi := by
  change -2147483648 ≤ (n:Int) ∧ (n:Int) ≤ 2147483647
  omega
private theorem decode (h : n < 2^31) : signed.rep.decode n.toUInt64 = (n:Int) := by
  rw [←asWord]
  exact signed.rep.decode_intWord _ (fits h)

theorem setMax_eval (h : n < 2^31) : setMax.eval n.toUInt64 0 = some n.toUInt64 := by
  change some (intWord (signed.rep.decode (intWord (signed.rep.decode n.toUInt64)))) = _
  rw [decode h,asWord,decode h,asWord]
theorem cast_eval (h : n < 2^31) : cast.eval n.toUInt64 0 = some n.toUInt64 := by
  have val : IntDomain.word.rep.decode n.toUInt64 = (n:Int) := by
    rw [←asWord]
    apply IntRep.decode_intWord
    change 0 ≤ (n:Int) ∧ (n:Int) ≤ 2^64-1
    omega
  have ok : signed.contains n := by simp [IntDomain.contains,(fits h).1,(fits h).2]
  change (if !signed.contains (IntDomain.word.rep.decode n.toUInt64) then none else
    some (intWord (signed.rep.decode (intWord (IntDomain.word.rep.decode n.toUInt64))))) = _
  rw [val,ok,asWord,decode h,asWord]
  rfl
theorem lt_eval (h : n < 2^31) (k : m < 2^31) :
    lt.eval n.toUInt64 m.toUInt64 = some (if n < m then 1 else 0) := by
  change some (intWord (IntDomain.word.rep.decode (intWord
    (if signed.rep.decode n.toUInt64 < signed.rep.decode m.toUInt64 then 1 else 0)))) = _
  rw [decode h,decode k]
  simp only [Int.ofNat_lt]
  split <;> rfl
end ViveProofs.Libraries.Authored.Numbers.Rows.Finite
