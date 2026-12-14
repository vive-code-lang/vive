-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Values
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.FrameOccupancy.Composition

variable {resources : Resources}

theorem Matches.scalar (seen : Matches rs args a slots)
    (ran : scalarResult slots op = .ok (some x)) : (scalarPlace rs a op).Holds rs args (some x) := by
  cases op
  case copy i =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    exact source_slot read ▸ seen.slot i
  case project i path =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    cases kind : Composition.selected rs a[i]! path <;> simp only [scalarPlace,kind,Option.map_some,Option.getD_some]
    · trivial
    · exact Fact.stored (seen.selected kind read)
  all_goals refine ⟨x,rfl,?_⟩
  case integer | toInt =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    try obtain ⟨_,_,done⟩ := Result.bind_ok done
    have ⟨_,_,eq⟩ := Option.map_eq_some.mp (Except.ok.inj done)
    rw [← eq]
    exact Shaped.integer _ _
  case boolSet => cases ran; exact .word
  case wordOfOctet =>
    obtain ⟨v,_,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    exact .word
  case octetOfWord | fromBits =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    try dsimp only at done
    split at done <;> cases done
    constructor
  all_goals
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    repeat' obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases done
    constructor

theorem projection_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : projection records a typed op = some edges) :
    edges.observed records args out := by
  cases op <;> try contradiction
  case scalar dst fn =>
    simp only [projection] at known
    split at known <;> cases known
    obtain ⟨v,result,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    · exact ⟨_,by simp only [scalar_refused result,if_true],seen⟩
    · exact seen.put dst (seen.scalar result)
  case borrow dst src path =>
    simp only [projection] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    obtain ⟨root,fromSlot,projected⟩ := place_read read
    cases done
    exact seen.put dst (Fact.project (fromSlot ▸ seen.slot src) projected (.reference (seen.selected ‹_› read)))
  case borrowCell dst src index =>
    simp only [projection] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨ok,slots⟩ | ⟨root,_,_,fromSlot,projected,ok,slots⟩ := resident_read ran <;>
      simp only [Edges.observed,ok,slots]
    · exact ⟨_,rfl,seen⟩
    · exact seen.put dst (Fact.project (fromSlot ▸ seen.slot src) (.cell projected)
        (.reference (seen.residentOf ‹_› fromSlot projected)))

end Vive.Core.Reference.FrameOccupancy.Composition
