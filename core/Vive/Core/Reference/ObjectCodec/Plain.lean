-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Image
import Vive.Core.IR.Object.Proof

namespace Vive.Core.Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s : ObjectShape}

private def extent (ps : List (ObjectShape × Nat)) :=
  (ps.map (fun p => p.1.layout.size)).sum

private theorem Ordered.extent_bound (h : Ordered lo hi ps) : lo + extent ps ≤ hi := by
  induction ps generalizing lo with
  | nil => simpa [extent] using h.bound
  | cons p ps ih =>
    obtain ⟨t,k⟩ := p
    have := ih h.2
    have := h.1
    change lo + (t.layout.size + extent ps) ≤ hi
    omega

private theorem Ordered.dense (h : Ordered lo hi ps) (full : lo + extent ps = hi)
    (start : lo ≤ i) (stop : i < hi) :
    ∃ t k, (t,k) ∈ ps ∧ k ≤ i ∧ i < k+t.layout.size := by
  induction ps generalizing lo with
  | nil => simp [extent] at full; omega
  | cons p ps ih =>
    obtain ⟨t,k⟩ := p
    have := h.1
    have := h.2.extent_bound
    change lo + (t.layout.size + extent ps) = hi at full
    by_cases hit : i < k+t.layout.size
    · exact ⟨t,k,.head _,by omega,hit⟩
    obtain ⟨u,j,has,inside⟩ := ih h.2 (by omega) (by omega)
    exact ⟨u,j,.tail _ has,inside⟩

private theorem plain_part (plain : s.bytePlain) (hit : (t,k) ∈ parts s) : t.bytePlain := by
  cases s with
  | scalar => cases hit
  | array n e =>
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
    cases (Prod.mk.inj eq).1
    simpa [ObjectShape.bytePlain] using plain
  | product =>
    simp only [ObjectShape.bytePlain, Bool.and_eq_true, List.all_eq_true] at plain
    exact plain.1 ⟨t,(List.of_mem_zip hit).1⟩ (by simp)

private theorem full_extent (plain : s.bytePlain) (many : composite s) :
    extent (parts s) = s.layout.size := by
  cases s with
  | scalar => contradiction
  | array n e =>
    rw [ObjectShape.layout]
    simp only [parts, extent, List.map_map, Function.comp_def]
    have each (xs : List Nat) : (xs.map (fun _ => e.layout.size)).sum = xs.length * e.layout.size := by
      induction xs <;> simp [*, Nat.succ_mul, Nat.add_comm]
    simp [each]
  | product a fs =>
    have sizes : (parts (.product a fs)).map Prod.fst = fs := by
      apply List.ext_getElem (by simp [parts, ObjectShape.product_offsets])
      intro i ha hb
      simp [parts]
    rw [ObjectShape.bytePlain, Bool.and_eq_true] at plain
    have total := beq_iff_eq.mp plain.2
    unfold extent
    rw [← total]
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun (ts : List ObjectShape) => (ts.map (·.layout.size)).sum) sizes

/-- Every byte of a plain object belongs to a scalar member. -/
theorem plain_member {s : ObjectShape} (ok : aligned s) (plain : s.bytePlain) (lo : off ≤ i) (hi : i < off+s.layout.size) :
    MemberByte i s off := by
  by_cases many : composite s
  · obtain ⟨t,k,hit,left,right⟩ := (geometry ok).2.dense
      (by simpa using full_extent plain many) (Nat.zero_le (i-off)) (by omega)
    exact member ok hit (plain_member (aligned_part ok hit) (plain_part plain hit) (by omega) (by omega))
  · cases s <;> first | exact .scalar lo hi | contradiction
termination_by sizeOf s
decreasing_by exact smaller hit

private theorem plain_scalar (plain : (ObjectShape.scalar t).bytePlain) (w : UInt64) :
    (decode t w).isSome := by
  have full (r : IntRep) : (IntDomain.full r).contains ((IntDomain.full r).rep.decode w) := by
    simpa [IntDomain.full,IntDomain.contains] using decoded r w
  cases t <;> simp only [ObjectShape.bytePlain] at plain <;> try contradiction
  case fp => rfl
  case word => simp [decode,Ty.intDomain?,IntDomain.word,full,guard]
  case octet => simp [decode,Ty.intDomain?,IntDomain.octet,full,guard]
  case integer d =>
    have eq : d.storage = IntDomain.full d.storage.rep := beq_iff_eq.mp plain
    simp only [decode,Ty.intDomain?]
    rw [eq]
    simp [full,guard]

private theorem all_decoded (ps : List (ObjectShape × Nat))
    (each : ∀ t k, (t,k) ∈ ps → (readObject t data (offset+k)).isSome) :
    (decodeParts data offset ps).isSome := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨t,k⟩ := p
    obtain ⟨_,head⟩ := Option.isSome_iff_exists.mp (each _ _ (.head _))
    obtain ⟨_,tail⟩ := Option.isSome_iff_exists.mp (ih fun t k h => each t k (.tail _ h))
    simp only [decodeParts] at tail ⊢
    simp [List.mapM_cons,head,tail]

/-- Padding does not participate in decoding. Every member must accept
    all bit patterns, including the leaves of nested products. -/
theorem plain_decodes {s : ObjectShape} (plain : s.plain) : (readObject s data off).isSome := by
  by_cases many : composite s
  · rw [decode_parts many,Option.isSome_map']
    apply all_decoded
    intro t k hit
    have leaf : t.plain := by
      cases s with
      | scalar => cases hit
      | array n e =>
        obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
        cases (Prod.mk.inj eq).1
        simpa [ObjectShape.plain] using plain
      | product =>
        rw [ObjectShape.plain,List.all_eq_true] at plain
        exact plain ⟨t,(List.of_mem_zip hit).1⟩ (by simp)
    exact plain_decodes leaf
  · cases s <;> try contradiction
    rw [read_scalar]
    rw [ObjectShape.plain] at plain
    exact plain_scalar plain _
termination_by sizeOf s
decreasing_by exact smaller hit

theorem array_decodes (plain : (ObjectShape.scalar t).bytePlain) :
    (readObject (.array n (.scalar t)) data off).isSome :=
  plain_decodes (by simpa [ObjectShape.plain] using plain)

theorem array_items (plain : s.plain) : ∃ vs, readObject (.array n s) data off = some (.record vs) := by
  have known := plain_decodes (s := .array n s) (data := data) (off := off) (by rwa [ObjectShape.plain])
  rw [decode_parts (s := .array n s) rfl,Option.isSome_map'] at known
  obtain ⟨vs,read⟩ := Option.isSome_iff_exists.mp known
  exact ⟨vs,by rw [decode_parts (s := .array n s) rfl,read]; rfl⟩

/-- Every representation of a fitted plain object decodes. -/
theorem plain_read {s : ObjectShape} (ok : aligned s) (plain : s.bytePlain)
    (room : off+s.layout.size ≤ data.size) : (readObject s data off).isSome := by
  by_cases many : composite s
  · rw [decode_parts many,Option.isSome_map']
    apply all_decoded
    intro t k hit
    have := ((geometry ok).2.part hit).2
    exact plain_read (aligned_part ok hit) (plain_part plain hit) (by omega)
  · cases s <;> try contradiction
    rw [read_scalar]
    exact plain_scalar plain _
termination_by sizeOf s
decreasing_by exact smaller hit

end Vive.Core.Reference.ObjectCodec
