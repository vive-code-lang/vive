-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Storage

namespace Vive.Core.Reference.FrameOccupancy.Composition

variable {resources : Resources}

def octets (a : Facts) : Op → Option Edges
  | .returnOctets _ src edit =>
    if !edit || a[src]! == .data (.buffer .octet) then some {yes := a} else none
  | _ => none

theorem octets_sound (seen : Matches rs args a s)
    (ran : runOp policy s mem op = .ok out) (known : octets a op = some edges) :
    edges.observed rs args out := by
  cases op <;> try contradiction
  case returnOctets dst src edit =>
    simp only [octets] at known
    split at known <;> cases known
    rename_i will
    obtain ⟨⟨v,m⟩,read,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨view,_,more⟩ := Result.bind_ok read
    obtain ⟨value,held,more⟩ := Result.bind_ok more
    cases edit
    · simp only [Bool.not_false,↓reduceIte,pure_bind] at more
      split at more
      · obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more
        cases done
        have current := source_slot held
        rw [← current]
        by_cases h : src < s.size
        · simp [Edges.observed,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,getElem!_pos s src h,seen]
        · simp [Edges.observed,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,seen]
      · cases more
        have current := source_slot held
        rw [← current]
        by_cases h : src < s.size
        · simp [Edges.observed,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,getElem!_pos s src h,seen]
        · simp [Edges.observed,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h,seen]
    · have typed : a[src]! = .data (.buffer .octet) := by simpa using will
      cases seen.value (shape := .buffer .octet) (.inr (by rw [typed]; rfl)) held
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at more
      split at more
      · obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more
        cases done
        exact seen.update typed (.buffer (by
          intro b hit; obtain ⟨n,_,rfl⟩ := Array.mem_map.mp hit; exact .octet))
      · cases more
        exact seen.update typed (.buffer (by
          intro b hit; obtain ⟨n,_,rfl⟩ := Array.mem_map.mp hit; exact .octet))

end Vive.Core.Reference.FrameOccupancy.Composition
