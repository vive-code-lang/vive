-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Intrinsic

/-! Exactly the unshadowed names in the value prelude are available.
    Its finite numeric part bounds the set of possible specializations. -/
namespace ViveProofs.Surface.Intrinsic
open Vive.Surface.Intrinsic
open Vive.Core

def widths := ["i8","u8","i16","u16","i32","u32","i64","u64"]
def integers := ["Word","word"] ++ widths
def names := ["Bool","bool","Bytes","bytes","Words","words"] ++ integers

theorem fixed_width : (IntRep.ofName? n).isSome ↔ n ∈ widths := by
  unfold IntRep.ofName?
  split <;> simp_all [widths]

theorem integer_name : (integer? n).isSome ↔ n = "word" ∨ n ∈ widths := by
  unfold integer?
  split <;> simp_all [fixed_width]

theorem view_name : (view? n).isSome ↔ n ∈ ["Bytes","bytes","Words","words"] := by
  unfold view?
  split <;> simp_all

theorem available : (lookup? n declared).isSome ↔ declared n = false ∧ n ∈ names := by
  unfold lookup?
  simp only [Bind.bind,Option.bind,Option.pure_def]
  split
  · simp_all
  rename_i unshadowed
  simp only [Bool.not_eq_true] at unshadowed
  simp only [unshadowed,true_and]
  split
  · rename_i b
    simp [boolean] at b
    rcases b with rfl | rfl <;> simp [names]
  rename_i notBool
  cases view : view? n with
  | some k =>
    have v := (view_name (n := n)).mp (by simp [view])
    have : n ∈ names := List.mem_append.mpr (.inl (.tail _ (.tail _ v)))
    simp [this]
  | none =>
    have v := mt (view_name (n := n)).mpr (by simp [view])
    simp [boolean] at notBool
    simp at v
    simp [names,integers,notBool,v]
    by_cases word : n = "word"
    · simp [word,integer?]
      cases declared "Word" <;> simp
    by_cases upper : n = "Word"
    · simp [upper]
    simp [word,upper]
    cases num : integer? n <;> simpa [num,word] using (integer_name (n := n))

theorem unqualified (h : n ∈ names) : '.' ∉ n.toList := by
  have all : ∀ x ∈ names, '.' ∉ x.toList := by decide
  exact all n h

theorem interval (hit : lookup? n declared = some (.integer d)) :
    n ∈ integers ∧ ∃ r, d = IntDomain.full r := by
  simp only [lookup?,Bind.bind,Option.bind,Option.pure_def] at hit
  repeat' first | contradiction | split at hit
  all_goals simp at hit
  all_goals subst d
  · rename_i name
    exact ⟨by simp [integers,eq_of_beq name],_,rfl⟩
  · rename_i integer
    have mem := (integer_name (n := n)).mp (by simp [integer])
    refine ⟨by simp [integers,mem],?_⟩
    unfold integer? at integer
    split at integer
    · cases Option.some.inj integer; exact ⟨_,rfl⟩
    · obtain ⟨r,_,rfl⟩ := Option.map_eq_some.mp integer
      exact ⟨r,rfl⟩

theorem nonzero (hit : lookup? n declared = some (.integer d)) : d.hi ≠ 0 := by
  obtain ⟨⟨s,w⟩,rfl⟩ := (interval hit).2
  cases s <;> cases w <;> decide

end ViveProofs.Surface.Intrinsic
