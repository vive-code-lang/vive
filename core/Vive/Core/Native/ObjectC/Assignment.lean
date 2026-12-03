-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Scripts

namespace Vive.Core.Native.ObjectC
open C.Objects (Inputs Storage encode buffer_byte buffer_size)
open C.Scalar (Place Number Expr CType)
open Reference Reference.ObjectCodec

private theorem converted (r : IntRep) (x : Int) :
    low (intWord ((CType.fixed r).convert x)) (r.bits/8) = low (intWord x) (r.bits/8) := by
  apply UInt64.toNat_inj.mp
  rw [low_nat,low_nat]
  have lhs := intWord_nat ((CType.fixed r).convert x)
  have rhs := intWord_nat x
  have eq : ((CType.fixed r).convert x) % (2^r.bits) = x % (2^r.bits) := by
    simp only [CType.convert,CType.bits]
    split <;> simp
  generalize (CType.fixed r).convert x = y at *
  obtain ⟨sign,w⟩ := r
  cases w <;> simp [IntRep.bits,IR.WordWidth.bits] at eq ⊢ <;> omega

/-- The source number supplies the logical carrier in the declared
    width. High bits may differ when the worker narrows a local. -/
def Bits (v : Int) (bits : UInt64) : Storage → Prop
  | .flag => (v = 0 ∧ bits = 0) ∨ (v ≠ 0 ∧ bits = 1)
  | .integer r => low (intWord v) (r.bits/8) = low bits (r.bits/8)

private theorem small (s : Storage) : s.width ≤ 8 := by
  cases s with
  | flag => decide
  | integer r => obtain ⟨_,w⟩ := r; cases w <;> decide +revert

theorem assignment {n : Number} {s : Storage} (h : Bits n.val bits s) (hit : i < s.width) :
    (s.assign n).data[i]? = some (lane bits i) := by
  simp only [Storage.assign,C.Objects.encode,buffer_byte hit]
  cases s with
  | flag =>
    rcases h with ⟨eq,rfl⟩ | ⟨eq,rfl⟩ <;> simp [eq,lane]
  | integer r =>
    change some (lane (intWord ((CType.fixed r).convert n.val)) i) = _
    have both := (converted r n.val).trans h
    have len := small (.integer r)
    change i < r.bits/8 at hit
    change r.bits/8 ≤ 8 at len
    rw [←lane_low (intWord _) len hit,both,lane_low bits len hit]

private theorem width {t : Ty} (k : stage (.scalar t) = some c) :
    (ObjectShape.scalar t).layout.size = c.width := by
  cases t <;> try contradiction
  case fp p => cases p <;> cases k <;> rw [ObjectShape.layout] <;> rfl
  all_goals cases k; rw [ObjectShape.layout.eq_def]; rfl

def ImageAt (s : ObjectShape) (v : Value) (bytes : ByteArray) :=
  s.layout.size ≤ bytes.size ∧ Image Pattern (fetch bytes) s 0 v

/-- Physical inputs for a write. An aggregate supplies initialized
    scalar member bytes. A scalar supplies its pre-assignment C number. -/
def Incoming (env : Inputs α) (p : Place) (s : ObjectShape) (v : Value) :=
  match stage s with
  | none => ∃ bytes, env.aggregate p = some bytes ∧ ImageAt s v bytes
  | some c => ∃ n bits, (Expr.load (.outer p)).eval env.vars = some n ∧ Carrier v bits ∧ Bits n.val bits c

theorem Incoming.materialized {env : Inputs α} (h : Incoming env p s v) :
    ∃ bytes, env.bytes p (stage s) = some bytes ∧ ImageAt s v bytes := by
  unfold Incoming at h
  cases sel : stage s with
  | none => simp only [sel] at h; exact h
  | some k =>
    simp only [sel] at h
    obtain ⟨n,bits,read,val,rep⟩ := h
    cases s <;> try contradiction
    have eq := width sel
    refine ⟨k.assign n,by simp [Inputs.bytes,read],?_,.scalar val ?_⟩
    · simp [Storage.assign,C.Objects.encode,eq]
    · intro i hit
      simp only [fetch,Nat.zero_add]
      exact assignment rep (eq ▸ hit)

end Vive.Core.Native.ObjectC
