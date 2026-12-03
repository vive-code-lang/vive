-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Plan

/-! Execute each memcpy against the current heap. The disjointness
premise protects the original source during both endpoint copies.
Outside the destination interval the entire heap is preserved. -/
namespace ViveProofs.Renderer.Copying

open Vive.C.Copying

def Disjoint (n src dst : Nat) := src+n ≤ dst ∨ dst+n ≤ src

def Inside (n base i : Nat) := base ≤ i ∧ i < base+n
instance : Decidable (Inside n base i) := by unfold Inside; infer_instance

def copied (n src dst : Nat) (heap : Bytes α) := fun i =>
  if Inside n dst i then heap (src+(i-dst)) else heap i

private theorem cons (src dst : Nat) (heap : Bytes α) (p : Segment) (ps : List Segment) :
    copy (p :: ps) src dst heap = copy ps src dst (Segment.write src dst heap p) := rfl

private theorem portion (heap : Bytes α) (i : Nat) (ps : List Segment)
    (sep : Disjoint n src dst) (valid : ∀ p ∈ ps, p.offset + p.width ≤ n) :
    copy ps src dst heap i = if dst ≤ i ∧ Covered ps (i-dst) then heap (src+(i-dst)) else heap i := by
  induction ps generalizing heap with
  | nil => simp [copy,Covered]
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    rw [cons,ih _ rest]
    by_cases hit : dst ≤ i ∧ Covered ps (i-dst)
    · obtain ⟨q,member,pos⟩ := hit.2
      have lt := Nat.lt_of_lt_of_le pos.2 (rest q member)
      have all : dst ≤ i ∧ Covered (p :: ps) (i-dst) := ⟨hit.1,q,List.mem_cons_of_mem _ member,pos⟩
      have free : ¬(dst ≤ src+(i-dst) ∧ p.includes (src+(i-dst)-dst)) := by
        unfold Disjoint at sep
        unfold Segment.includes
        omega
      rw [if_pos hit,if_pos all,Segment.write,if_neg free]
    · have same : (dst ≤ i ∧ Covered (p :: ps) (i-dst)) ↔ dst ≤ i ∧ p.includes (i-dst) := by
        have cases_ : Covered (p :: ps) (i-dst) ↔ p.includes (i-dst) ∨ Covered ps (i-dst) := by simp [Covered]
        simp only [cases_,and_or_left,hit,or_false]
      simp only [if_neg hit,Segment.write,same]

theorem result (h : Complete n ps) (sep : Disjoint n src dst) (heap : Bytes α) :
    copy ps src dst heap = copied n src dst heap := by
  funext i
  rw [portion heap i ps sep h.valid]
  have ok : (dst ≤ i ∧ Covered ps (i-dst)) ↔ Inside n dst i := by rw [h.exact]; unfold Inside; omega
  simp only [copied,ok]

theorem transfer (fit : count*elem ≤ maxSize) (sep : Disjoint (count*elem) src dst) (heap : Bytes α) :
    expected.transfer maxSize count elem src dst heap = copied (count*elem) src dst heap :=
  result (plan fit) sep heap

theorem linked (parsed : Checked header) (fit : count*elem ≤ maxSize) (sep : Disjoint (count*elem) src dst)
    (heap : Bytes α) :
    (read header).map (·.transfer maxSize count elem src dst heap) = some (copied (count*elem) src dst heap) := by
  rw [parsed]
  exact congrArg some (transfer fit sep heap)

theorem bytes (parsed : Checked header) (fit : n ≤ maxSize) (sep : Disjoint n src dst) (heap : Bytes α) :
    (read header).map (·.bytes maxSize n src dst heap) = some (copied n src dst heap) := by
  rw [parsed]
  change some (expected.transfer maxSize n 1 src dst heap) = _
  rw [transfer (by simpa using fit) (by simpa using sep),Nat.mul_one]

end ViveProofs.Renderer.Copying
