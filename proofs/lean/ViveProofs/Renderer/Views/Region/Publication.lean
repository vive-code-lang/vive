-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Values

/-!
# Restoring the single physical result of a native reduction

Writing the carrier to the addressed output preserves every other
formal's storage. The new word has the declared precision and
introduces no pointer or mutable view, so the caller's original
loan and footprint assumptions hold after publication.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Region (Kernel)
open Native.ViewC.Region (recipe)
open IEEE.Ambient (wordBits)
open ViveProofs.Arithmetic.Ambient (wordBits_nat)
variable {k : Kernel} {s out args : Slots} {m : Memory} {c : C.Views.Slots} {w : C.Views.Worker}

theorem carries (x : IEEE.Raw k.data.p) : Holds m ((recipe k.data).outputs x) (.word (wordBits x)) := by
  unfold Reference.Ambient.Region.Plan.outputs
  split
  · rw [←encoded x]
    exact .fp
  · exact .word

private theorem size_of {n : Nat} (eq : out.extract 0 n = args) (len : args.size = n) : n ≤ out.size := by
  have h := congrArg Array.size eq
  simp only [Array.size_extract,len] at h
  omega

private theorem pertains {n : Nat} {i : Nat} (eq : out.extract 0 n = args) (len : args.size = n) (hi : i < n) :
    args[i]? = out[i]? := by
  have enough := size_of eq len
  rw [←eq,Array.getElem?_extract,if_pos (by omega),Nat.zero_add]

theorem published {q : CheckedProc} {v : Value} {n : UInt64} {dst : Nat}
    (prev : Projection.Published w m (entrySlots q args) c) (len : args.size = w.params.length)
    (write : out.extract 0 w.params.length = args.set! dst (some v)) (held : Holds m v (.word n)) :
    Projection.Published w m out (C.Views.Region.published dst c n) := by
  let actual := args.set! dst (some v)
  have amt : actual.size = w.params.length := by simp [actual,len]
  refine ⟨by simp [C.Views.Region.published,prev.extent],size_of write amt,by simpa [C.Views.Region.published] using prev.prefix_.right,?_⟩
  intro i value hi hit
  have data := (pertains write amt hi).trans hit
  have bounded : i < args.size := by omega
  have result_ : i < c.size := Nat.lt_of_lt_of_le hi prev.prefix_.right
  by_cases use_ : dst = i
  · subst i
    simp [bounded] at data
    cases data
    exact ⟨_,by simp [C.Views.Region.published,result_],held⟩
  simp [use_] at data
  have origin : (entrySlots q args)[i]? = some (some value) := (Array.getElem?_append_left bounded).trans data
  obtain ⟨y,read,keep⟩ := prev.prefix_.has hi origin
  exact ⟨_,by simp [C.Views.Region.published,use_,read],keep⟩

theorem fits_word (v : IEEE.Raw p) (narrow : p = .binary32) : (wordBits v).toNat < 2^32 := by
  rw [wordBits_nat]
  have precise := v.isLt
  have n : p.width = 32 := by rw [narrow];rfl
  simpa only [n] using precise

theorem normalized {value : UInt64} (valid : C.Views.Normalized w.vars c)
    (narrow : C.Views.word32 w.vars dst → value.toNat < 2^32) :
    C.Views.Normalized w.vars (C.Views.Region.published dst c value) := by
  intro i x hit low
  by_cases same : dst = i
  · subst i
    have inside : dst < c.size := by simpa [C.Views.Region.published] using (Array.getElem?_eq_some_iff.mp hit).1
    simp [C.Views.Region.published,inside] at hit
    rw [←hit]
    exact narrow low
  · simp [C.Views.Region.published,same] at hit
    exact valid hit low

theorem remote {n : Nat} (cur : ∀ (i k : Nat) (v : UInt64), i < n → c[i]! ≠ some (.loan (some k) v)) (value : UInt64) :
    ∀ (i home : Nat) (v : UInt64), i < n → (C.Views.Region.published dst c value)[i]! ≠ some (.loan (some home) v) := by
  intro i home v valid bad
  rw [getElem!_def] at bad
  by_cases same : dst = i
  · subst i
    by_cases inside : dst < c.size <;>
      simp [C.Views.Region.published,inside,Array.getElem?_setIfInBounds] at bad
  · apply cur i home v valid
    rw [getElem!_def]
    simpa [C.Views.Region.published,same] using bad

theorem footprint_kept {word : UInt64} (w : C.Views.Worker) :
    Group.Within (footprint w.vars (C.Views.Region.published dst c word)) (footprint w.vars c) := by
  rintro region i ⟨j,d,edit,view,cover⟩
  by_cases same : dst = j
  · subst j
    have lt : dst < c.size := by simpa [C.Views.Region.published] using (Array.getElem?_eq_some_iff.mp view).1
    simp [C.Views.Region.published,lt] at view
  · refine ⟨j,d,edit,?_,cover⟩
    simpa [C.Views.Region.published,same] using view

end ViveProofs.Renderer.Views.Region
