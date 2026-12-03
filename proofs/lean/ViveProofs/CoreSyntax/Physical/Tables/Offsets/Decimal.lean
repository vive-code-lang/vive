-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Fields
import ViveProofs.CoreSyntax.Physical.Tables.Procedure

/-! Rendering one decimal endpoint per row preserves the ordered
    natural numbers, subject to the selected storage width. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Core (Line WordWidth)
open Vive.Core.WordTable (scalar)

private theorem small {n : Nat} (h : n < 2^64) : (n.toUInt64).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem numeral (n : Nat) (fit : n < 2^64) : Numeral (toString n) n.toUInt64.toNat := by
  rw [small fit]
  exact .inl ((Text.toNat_iff _).mp (((Text.Fields.digits_iff n).mpr rfl).parse))

private theorem value (n : Nat) (fit : n < 2^64) :
    Entry w (toString n) ns ↔ n < 2^w.bits ∧ ns = [n.toUInt64] := by
  have expected : Scalar w (toString n) n.toUInt64 := .inl (numeral n fit)
  constructor
  · intro h
    cases h with
    | one s ok =>
      have e := Except.ok.inj ((scalar_iff.mpr s).symm.trans (scalar_iff.mpr expected))
      cases e
      exact ⟨by simpa [Fits,small fit] using ok,rfl⟩
    | bytes l =>
      have e := quoted l
      rw [expected.unquoted] at e
      contradiction
  · rintro ⟨ok,rfl⟩
    exact .one expected (by simpa [Fits,small fit] using ok)

private theorem empty (h : Series p [] vals) : vals = [] := by
  obtain ⟨_,e,rfl⟩ := h
  cases e; rfl

private theorem just {p : α → List UInt64 → Prop} : Series p [x] vals ↔ p x vals := by
  constructor
  · intro h
    obtain ⟨_,_,f,t,rfl⟩ := h.split
    simpa [empty t] using f
  · intro h
    simpa using Series.cons h .nil

theorem decimal (ns : List Nat) (bound : ∀ n ∈ ns, n < 2^64)
    (orig : (lines : List Line).map Line.words = ns.map (fun n => [toString n])) :
    Rows wd lines vals ↔ (∀ n ∈ ns, n < 2^wd.bits) ∧ vals = ns.map Nat.toUInt64 := by
  induction ns generalizing lines vals with
  | nil =>
    cases lines with
    | nil => simpa using (show Rows wd [] vals ↔ vals = [] from ⟨empty,fun e => by cases e; exact .nil⟩)
    | cons _ _ => cases orig
  | cons n ns ih =>
    cases lines with
    | nil => cases orig
    | cons ln ls =>
      obtain ⟨first,rest⟩ := List.cons.inj orig
      have h {vs} : Row wd ln vs ↔ n < 2^wd.bits ∧ vs = [n.toUInt64] := by
        unfold Row
        rw [first,just,value n (bound n (.head _))]
      have next {vs} := ih (vals := vs) (fun x m => bound x (.tail _ m)) rest
      constructor
      · intro items
        obtain ⟨a,b,x,xs,rfl⟩ := items.split
        obtain ⟨ok,rfl⟩ := h.mp x
        obtain ⟨more,rfl⟩ := next.mp xs
        exact ⟨List.forall_mem_cons.mpr ⟨ok,more⟩,rfl⟩
      · rintro ⟨ok,rfl⟩
        obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
        exact Series.cons (h.mpr ⟨a,rfl⟩) (next.mpr ⟨b,rfl⟩)

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
