-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Storage

namespace Vive.Core.Reference.FrameOccupancy.Composition

variable {resources : Resources}

/-- A successful reserve either keeps the complete store or installs the
    growth function of that very store. A declined request retains it. -/
inductive Reserve (policy : RunPolicy) (s : Slots) (m : Memory) (i : Nat) : Effect → Prop where
  | unchanged : Reserve policy s m i ⟨true,s,m⟩
  | refused (deny : Reference.request policy m k = (false,after)) : Reserve policy s m i ⟨false,s,after⟩
  | grown (held : liveAt s i = .ok v) (grow : v.growth = some (old,g))
      (more : old < n) (allowed : Reference.request policy m (n-old) = (true,after)) :
      Reserve policy s m i ⟨true,s.set! i (some (g n)),after⟩

theorem reserve_step (ran : runOp policy s m (.reserve i cap) = .ok out) : Reserve policy s m i out := by
  obtain ⟨v,held,next⟩ := Result.bind_ok ran
  dsimp only at next
  split at next <;> try contradiction
  rename_i old g store
  obtain ⟨n,_,done⟩ := Result.bind_ok next
  split at done
  · cases done; exact .unchanged
  cases issued : Reference.request policy m (n.toNat-old) with
  | mk ok after =>
    cases ok <;> simp only [issued,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at done <;> cases done
    · exact .refused issued
    · exact .grown held store (by omega) issued

def growth (a : Facts) : Op → Option Edges
  | .reserve i _ =>
    if a[i]! matches .data .owner | .data (.buffer _) | .data (.indexed _) then some ⟨a,some a⟩ else none
  | _ => none

theorem growth_sound (seen : Matches rs args a s)
    (ran : runOp policy s m op = .ok out) (known : growth a op = some edges) :
    edges.observed rs args out := by
  cases op <;> try contradiction
  case reserve i _ =>
    simp only [growth] at known
    split at known <;> try contradiction
    all_goals
      rename_i kind
      cases known
      cases reserve_step ran with
      | unchanged => exact seen
      | refused => exact ⟨_,rfl,seen⟩
      | grown held grow larger allowed =>
        have shape := seen.value (shape := a[i]!.kind.getD .value) (.inr (by rw [kind]; rfl)) held
        rw [kind] at shape
        cases shape
        cases grow
        apply seen.update kind
        first
        | exact .owner
        | exact .buffer (by assumption)
        | rename_i count items
          apply Shaped.indexed
          · simpa [IndexedBuffer.extend] using items
          · simp [IndexedBuffer.extend,occupiedCells,weight.append,← count]
            apply weight.zero; simp

end Vive.Core.Reference.FrameOccupancy.Composition
