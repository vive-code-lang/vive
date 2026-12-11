-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWord.Transfer.Proof
import ViveProofs.Optimization.WordFacts.Physical.Octets

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
def writes (slot : Nat) : WordOp → Bool
  | .set d _ | .countZeros _ d _ | .scalar d (.wordOfOctet _) | .bin _ d .. | .select _ d ..
  | .scalar d (.integer ..) | .byteLoad d .. | .octetLoad d .. => slot == d.home
  | .divmod q r .. => (slot == q.home || slot == r.home) && q.home != r.home
  | _ => true

private theorem promoted (raw : runOp policy s m (.scalar d (.wordOfOctet i)) = .ok out)
    (hit : Has out.slots d x) : x ≤ 255 := by
  obtain ⟨_,value,done⟩ := Result.bind_ok raw
  obtain ⟨v,_,read_⟩ := Result.bind_ok value
  cases v <;> cases read_
  cases done
  rw [written hit,UInt64.le_iff_toNat_le,UInt8.toNat_toUInt64]
  rename_i n _
  change n.toNat ≤ 255
  have := n.toNat_lt
  omega

private theorem divided (h : q ≠ r) (slots : i = q ∨ i = r)
    (raw : runOp policy s m (.divmod q r a b) = .ok out) (ok : out.ok) (hit : Has out.slots i z) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ 0 < y ∧ z = if i == q then x/y else x%y := by
  obtain ⟨x,left,more⟩ := Result.bind_ok raw
  obtain ⟨y,right,last⟩ := Result.bind_ok more
  split at last <;> cases last
  · contradiction
  rename_i nz
  refine ⟨x,y,left,right,?_,?_⟩
  · rw [UInt64.lt_iff_toNat_lt]
    have : y.toNat ≠ 0 := fun eq => nz (beq_iff_eq.mpr (UInt64.toNat_inj.mp eq))
    change 0 < y.toNat
    omega
  · rcases slots with e | e <;> subst i
    · simp only [beq_self_eq_true,↓reduceIte]
      exact written (kept (Range.set_other _ _ _ (by simpa using h)) hit)
    · simpa [h.symm] using written hit

private theorem picked (left : ReadsAt site s a x) (right : ReadsAt site s b y)
    (got : ReadsAt site s v z) : Picked (ReadsAt site s) a b v x y z := by
  refine ⟨got,?_,?_⟩
  · intro eq; subst v; exact Except.ok.inj (got.symm.trans left)
  · intro eq; subst v; exact Except.ok.inj (got.symm.trans right)

theorem calculates (raw : runOp policy s m (lowers site op) = .ok out)
    (ok : out.ok) (dest : writes i op) (hit : Has out.slots i z) : Calculates (ReadsAt site s) i op z := by
  unfold Calculates
  split <;> try trivial
  all_goals simp only [writes,beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at dest
  all_goals try subst i
  · obtain ⟨_,read_,done⟩ := Result.bind_ok raw
    cases done
    rw [written hit]
    exact read_
  · obtain ⟨x,read_,done⟩ := Result.bind_ok raw
    cases done
    exact ⟨x,read_,written hit⟩
  · exact promoted raw hit
  · exact fun converted => StoredWord.transfer_value raw hit (by simpa [ok] using converted)
  · exact divided dest.2 dest.1 raw ok hit
  · obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    exact ⟨x,y,left,right,written hit⟩
  · obtain ⟨x,left,more⟩ := Result.bind_ok raw
    obtain ⟨y,right,more⟩ := Result.bind_ok more
    obtain ⟨w,read_,done⟩ := Result.bind_ok more
    cases done
    rw [written hit]
    refine ⟨x,y,left,right,?_⟩
    apply picked left right
    split <;> split at read_ <;> first | exact read_ | contradiction
  · exact byte_bound raw ok hit
  · exact octet_bound raw ok hit

end ViveProofs.Optimization.WordFacts.Physical
