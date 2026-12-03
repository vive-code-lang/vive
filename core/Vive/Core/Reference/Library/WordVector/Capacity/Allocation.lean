-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Mutate
import Vive.Core.Reference.Library.WordVector.Capacity.Growth

/-! A reserve requests the capacity difference. Shrinking requests the new
    storage before releasing the old capacity. Both retain every live word. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

structure Outcome where
  ok : Bool
  vec : Buffer
  mem : Memory

def stay (r : Request) (ok : Bool) : Outcome := ⟨ok,r.vec,r.mem⟩

def expand (r : Request) (n : Nat) : Outcome :=
  if n ≤ r.vec.cap then stay r true else
  let (allowed,m) := Reference.request r.policy r.mem (n-r.vec.cap)
  if allowed then ⟨true,{r.vec with cap := n},m⟩ else ⟨false,r.vec,m⟩

def shrink (r : Request) (floor : Nat) : Outcome :=
  let target := max r.vec.len floor
  if r.vec.cap ≤ target then stay r true else
  let (allowed,m) := Reference.request r.policy r.mem target
  if allowed then ⟨true,{r.vec with cap := target},r.vec.disposed m⟩ else ⟨false,r.vec,m⟩

structure Preserves (r : Request) (o : Outcome) : Prop where
  valid : o.vec.Valid
  items : o.vec.items = r.vec.items
  refusal : o.ok = false → o.vec = r.vec ∧ o.mem.held = r.mem.held

theorem Preserves.stay (r : Request) (ok : Bool) : Preserves r (Capacity.stay r ok) :=
  ⟨r.valid,rfl,fun _ => ⟨rfl,rfl⟩⟩

private theorem denied (h : Reference.request p m n = (false,m')) : m'.held = m.held := by
  unfold Reference.request at h
  split at h
  · simp at h
  · obtain ⟨e,rfl⟩ := Prod.mk.inj h
    simp only [e,Bool.false_eq_true,↓reduceIte]

theorem Preserves.expand (r : Request) (h : n < 2^64) : Preserves r (Capacity.expand r n) := by
  unfold Capacity.expand
  split
  · exact stay ..
  · rename_i large
    generalize e : Reference.request _ _ _ = p
    rcases p with ⟨_ | _,m⟩
    · exact ⟨r.valid,rfl,fun _ => ⟨rfl,denied e⟩⟩
    · have b := r.valid.bound
      exact ⟨⟨show r.vec.len ≤ n by omega,h⟩,rfl,Bool.noConfusion⟩

theorem Preserves.shrink (r : Request) (floor : Nat) : Preserves r (Capacity.shrink r floor) := by
  unfold Capacity.shrink
  dsimp only
  split
  · exact stay ..
  · rename_i less
    generalize e : Reference.request _ _ _ = p
    rcases p with ⟨_ | _,m⟩
    · exact ⟨r.valid,rfl,fun _ => ⟨rfl,denied e⟩⟩
    · have fit := r.valid.fits
      exact ⟨⟨Nat.le_max_left ..,show max r.vec.len floor < 2^64 by omega⟩,rfl,Bool.noConfusion⟩

theorem expands (ok : (expand r n).ok = true) : (expand r n).vec.cap = max r.vec.cap n := by
  unfold expand at *
  by_cases h : n ≤ r.vec.cap
  · simp [h,stay,Nat.max_eq_left h]
  · simp only [h,↓reduceIte] at ok ⊢
    cases e : Reference.request _ _ _ with
    | mk allowed m =>
      rw [e] at ok
      cases allowed
      · contradiction
      · change n = max r.vec.cap n; omega

theorem shrinks (ok : (shrink r floor).ok = true) :
    (shrink r floor).vec.cap = min r.vec.cap (max r.vec.len floor) := by
  unfold shrink at *
  by_cases h : r.vec.cap ≤ max r.vec.len floor
  · simp [h,stay,Nat.min_eq_left h]
  · simp only [h,↓reduceIte] at ok ⊢
    cases e : Reference.request _ _ _ with
    | mk allowed m =>
      rw [e] at ok
      cases allowed
      · contradiction
      · change max r.vec.len floor = min r.vec.cap (max r.vec.len floor); omega

end Capacity

end Vive.Core.Reference.Library.WordVector
