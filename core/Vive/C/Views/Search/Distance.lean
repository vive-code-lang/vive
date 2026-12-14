-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Search.Memchr

/-!
# The span skipped by the forward memchr prefix

At a successful prefix evaluation, the computed distance ends at
the first matching byte or at the exclusive end. On an initialized
span the prefix has such a distance for every search word.
-/
namespace Vive.C.Views.Search

namespace Fast
variable {src : Views.Descriptor} {heap : Views.Heap} {key : UInt64}

def Hit (src : Views.Descriptor) (heap : Views.Heap) (key : UInt64) (at_ : Nat) : Prop :=
  ∃ b, src.load? heap at_.toUInt64 = some b ∧ b.toUInt64 = key

structure Distance (src : Views.Descriptor) (heap : Views.Heap) (key : UInt64)
    (start first stop found : Nat) : Prop where
  lower : first ≤ found
  upper : found ≤ stop
  before : ∀ i, first ≤ i → i < found → ¬Hit src heap key (start+i)
  result : found < stop → Hit src heap key (start+found)

private theorem walk (ok : skip.go src heap key start first count = some found) :
    Distance src heap key start first (first+count) found := by
  induction count generalizing first with
  | zero =>
    cases Option.some.inj ok
    exact ⟨by omega,by omega,by intros; omega,by intros; omega⟩
  | succ count ih =>
    obtain ⟨b,load,next⟩ := Option.bind_eq_some.mp ok
    by_cases same : b.toUInt64 = key
    · simp [same] at next
      subst found
      exact ⟨by omega,by omega,by intros; omega,fun _ => ⟨b,load,same⟩⟩
    · simp [same] at next
      obtain ⟨lower,upper,early,got⟩ := ih next
      refine ⟨by omega,by omega,?_,fun lt => got (by omega)⟩
      intro i a bnd
      by_cases equal : i = first
      · subst i
        rintro ⟨v,at_,eq⟩
        cases Option.some.inj (load.symm.trans at_)
        exact same eq
      · exact early _ (by omega) bnd

/-- The first two comparisons narrow only a key known to fit. -/
theorem byte_key (fit : key.toNat ≤ 255) : key.toUInt8.toUInt64 = key := by
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64,UInt64.toNat_toUInt8,Nat.mod_eq_of_lt (by omega)]

theorem no_byte (large : key.toNat > 255) (b : UInt8) : b.toUInt64 ≠ key := by
  intro eq
  rw [←eq,UInt8.toNat_toUInt64] at large
  have := b.toNat_lt
  omega

theorem distance (ok : skip src heap key start count = some found) :
    Distance src heap key start 0 count found := by
  unfold skip at ok
  split at ok
  · rename_i large
    cases Option.some.inj ok
    refine ⟨by omega,by omega,?_,by intros; omega⟩
    rintro i _ _ ⟨b,_,eq⟩
    exact no_byte large b eq
  · rw [byte_key (by omega)] at ok
    simpa using walk ok

private theorem complete (loaded : ∀ j, first ≤ j → j < first+count → (src.load? heap (start+j).toUInt64).isSome) :
    ∃ n, skip.go src heap key start first count = some n := by
  induction count generalizing first with
  | zero => exact ⟨first,rfl⟩
  | succ count ih =>
    obtain ⟨x,seen⟩ := Option.isSome_iff_exists.mp (loaded first (by omega) (by omega))
    by_cases found : x.toUInt64 = key
    · exact ⟨first,by rw [skip.go,seen]; simp [found]⟩
    · obtain ⟨next,ran⟩ := ih (first := first+1) (fun j l h => loaded j (by omega) (by omega))
      exact ⟨next,by rw [skip.go,seen]; simp [found,ran]⟩

theorem first_match (loaded : ∀ j, j < count → (src.load? heap (start+j).toUInt64).isSome) :
    ∃ n, skip src heap key start count = some n ∧ Distance src heap key start 0 count n := by
  have ran : ∃ n, skip src heap key start count = some n := by
    unfold skip
    split
    · exact ⟨count,rfl⟩
    · exact complete (fun j _ h => loaded j (by omega))
  obtain ⟨_,h⟩ := ran
  exact ⟨_,h,distance h⟩

end Fast

end Vive.C.Views.Search
