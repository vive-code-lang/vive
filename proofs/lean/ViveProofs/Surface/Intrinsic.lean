-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Surface.Intrinsic
import ViveProofs.Arithmetic.Admission

/-! The declaration reader and integer bounds agree on the fixed widths.
    Characterize every nullary built-in accepted by the shared type reader. -/
namespace ViveProofs.Surface.Intrinsic
open Vive.Surface.Intrinsic
open Vive.Core

def widths := ["i8","u8","i16","u16","i32","u32","i64","u64"]
def names := ["word","bool","str","f32","f64","owner","span","bytes","mutbytes"] ++ widths

theorem fixed_width : (IntRep.ofName? n).isSome ↔ n ∈ widths := by
  unfold IntRep.ofName? IntRep.byName?
  split <;> simp_all [widths]

theorem spelling_width (r : IntRep) : r.spelling ∈ widths := by
  exact fixed_width.mp (by simp [(Arithmetic.intRep_name_iff _ r).mpr rfl])

theorem integer_rep :
    integer? n = some r ↔ (n = "word" ∧ r = IntDomain.word.rep) ∨ n = r.spelling := by
  constructor
  · unfold integer?
    split
    · rename_i word
      intro hit
      exact .inl ⟨eq_of_beq word,(Option.some.inj hit).symm⟩
    · exact fun hit => .inr ((Arithmetic.intRep_name_iff _ _).mp hit)
  · rintro (⟨rfl,rfl⟩ | rfl)
    · rfl
    · rcases r with ⟨s,w⟩
      cases s <;> cases w <;> rfl

theorem integer_name : (integer? n).isSome ↔ n = "word" ∨ n ∈ widths := by
  unfold integer?
  split <;> simp_all [fixed_width]

theorem width_lookup (r : IntRep) :
    TypeExpr.builtinAtom r.spelling = some (.ofIntDomain (.full r)) := by
  rcases r with ⟨s,w⟩
  cases s <;> cases w <;> rfl

theorem representation (hit : integer? n = some r) :
    TypeExpr.builtinAtom n = some (if n = "word" then .word else .ofIntDomain (.full r)) := by
  rcases integer_rep.mp hit with ⟨rfl,rfl⟩ | rfl
  · rfl
  · rw [width_lookup]
    rcases r with ⟨s,w⟩
    cases s <;> cases w <;> rfl

theorem available : (TypeExpr.builtinAtom n).isSome ↔ n ∈ names := by
  constructor
  · unfold TypeExpr.builtinAtom
    split
    · unfold IntRep.byName?
      split <;> simp_all [names,widths]
    · split <;> simp_all [names]
  · have all : ∀ x ∈ names, (TypeExpr.builtinAtom x).isSome := by decide
    exact all n

theorem unqualified (h : n ∈ names) : '.' ∉ n.toList := by
  have all : ∀ x ∈ names, '.' ∉ x.toList := by decide
  exact all n h

end ViveProofs.Surface.Intrinsic
