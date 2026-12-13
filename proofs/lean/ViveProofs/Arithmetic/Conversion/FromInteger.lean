-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.FromInteger
import ViveProofs.Arithmetic.Conversion.Range
import ViveProofs.Arithmetic.Floating.Signed

/-! A single numeric cast rounds the input decoded at its declared width. -/
namespace ViveProofs.Arithmetic.Conversion.FromInteger
open Vive.Core
open Vive.Compiler.Correspondence.Conversion
open Vive.Compiler.Correspondence.Conversion.FromInteger
open Vive.IEEE (Precision Raw ofInt)
open Arithmetic.Floating (IntegerBits pack_spec)

theorem rounded (p : Precision) (n : Int) : IntegerBits p n (ofInt p n) := pack_spec _ _ _ _ _ Nat.zero_lt_one

def stored (p : Precision) (bits : Bool) (x : Raw p) : Reference.Value :=
  if bits then .word x.toNat.toUInt64 else .fp p x

private theorem read_source (d : IntDomain) : d.rep.decode ((source d).eval v) = d.rep.decode (v 0) := by
  unfold source
  split
  · rename_i byte
    cases beq_iff_eq.mp byte
    change IntDomain.octet.rep.decode (intWord (IntDomain.octet.rep.decode (v 0))) = _
    apply decode_exact
    rw [decode_eq]
    exact represent_range ..
  · rfl

theorem tree_eval (d : IntDomain) :
    (tree p d bits).eval v = some (stored p bits (ofInt p (d.rep.decode (v 0)))) := by
  cases bits <;> simp [tree,Tree.eval,Expression.eval,FloatTerm.eval,stored,read_source]

/-- The low bits as a two's-complement or unsigned integer. -/
def decoded (rep : IntRep) (x : UInt64) : Int :=
  let bits := BitVec.ofNat rep.bits x.toNat
  if rep.signed then bits.toInt else bits.toNat

theorem decoded_eq (r : IntRep) (x : UInt64) : r.decode x = decoded r x := by
  obtain ⟨signed,width⟩ := r
  have fit := x.toNat_lt
  cases signed <;> cases width <;>
    simp [decoded,BitVec.toInt_eq_toNat_cond,IntRep.decode,IntRep.lower,IntRep.bits,
      IntegerBounds.lower,IR.WordWidth.bits] <;> omega

theorem encoded_eval (r : IntRep) :
    (encoded p r bits).tree.eval v = some (stored p bits (ofInt p (decoded r (v 0)))) := by
  have read : r.decode ((widen r (.input 0)).eval v) = decoded r (v 0) := by
    rw [widen_eval,decode_exact]
    · exact decoded_eq r (v 0)
    · rw [decode_eq]; exact represent_range ..
  cases bits <;> simp [encoded,Tree.eval,Expression.eval,FloatTerm.eval,stored,read]

end ViveProofs.Arithmetic.Conversion.FromInteger
