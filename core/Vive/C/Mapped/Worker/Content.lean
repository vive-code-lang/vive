-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Projection

/-! Recognize the caller's member representation. A cast of a signed
count can wrap in C. Accept it as a declared length exactly when
its mathematical value fits. An array length accounts for all bytes
of the declared object. -/
namespace Vive.C.Mapped.Body

def Length.valid (m : Space) (obj : UInt64) (data : Cell) : Length → Bool
  | .counted path =>
    match m.member obj path with
    | some (.integer z) => 0 ≤ z && z < 2^64
    | _ => false
  | .array =>
    match data with
    | .array _ size stride => stride != 0 && size.toNat == (size / stride).toNat * stride.toNat
    | _ => false

private theorem unsigned (z : Int) : ((Buffer.castSize z).toNat : Int) = z % 2^64 := by
  rw [Buffer.castSize, UInt64.toNat_ofNat']
  omega

theorem Length.declares_iff {lens : Length} :
    lens.Declares m obj data n ↔ lens.valid m obj data ∧ lens.read m obj data = some n := by
  constructor
  · intro h
    have r := h.exact
    refine ⟨?_,r⟩
    cases h with
    | count hit =>
      simp [valid,hit]
      have := n.toNat_lt
      omega
    | array h pos =>
      simp [read,guard,pos] at r
      simpa [valid,pos,r] using h
  · intro ⟨v,r⟩
    cases lens with
    | counted path =>
      simp only [valid] at v
      split at v <;> try contradiction
      rename_i z found
      simp [read,found] at r
      simp only [Bool.and_eq_true,decide_eq_true_eq] at v
      apply Declares.count
      rw [found]
      have := unsigned z
      rw [r] at this
      congr 2
      omega
    | array =>
      cases data <;> try contradiction
      case array p size stride =>
        simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at v
        simp [read,guard,v.1] at r
        cases r
        exact .array v.2 v.1

def Projection.valid (m : Space) (obj : UInt64) : Projection → Bool
  | .span _ path count => (m.member obj path).any fun c => count.valid m obj c
  | _ => true

theorem Projection.content_iff {pr : Projection} :
    pr.Content m obj d ↔ pr.valid m obj ∧ pr.read m obj = some d := by
  constructor
  · intro h
    refine ⟨?_,h.exact⟩
    cases h <;> try rfl
    case span h _ n => simp [valid,h,(Length.declares_iff.mp n).1]
  · rintro ⟨fits,read_⟩
    cases pr with
    | span text p n =>
      obtain ⟨cell,hit,more⟩ := Option.bind_eq_some.mp read_
      obtain ⟨ptr,data,more⟩ := Option.bind_eq_some.mp more
      obtain ⟨cnt,sz,r⟩ := Option.bind_eq_some.mp more
      cases r
      exact .span hit data (Length.declares_iff.mpr ⟨by simpa [valid,hit] using fits,sz⟩)
    | word _ | flag _ | pointer _ | address _ | descriptor _ _ =>
      obtain ⟨cell,hit,read_⟩ := Option.bind_eq_some.mp read_
      cases cell <;> try contradiction
      cases read_
      first | exact .word hit (unsigned _) | exact .flag hit | exact .pointer hit | exact .address hit | exact .descriptor hit

def Projection.content? (pr : Projection) (m : Space) (obj : UInt64) : Option {d // pr.Content m obj d} :=
  if v : pr.valid m obj then
    match h : pr.read m obj with
    | some d => some ⟨d,content_iff.mpr ⟨v,h⟩⟩
    | none => none
  else none

end Vive.C.Mapped.Body
