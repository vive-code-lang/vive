-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Values
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.FrameOccupancy.Projection
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

theorem scalar_shaped (ran : scalarResult slots op = .ok (some x)) : Shaped rs (scalarLayout op) x := by
  cases op
  case copy | project => exact .value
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
  all_goals exact ⟨x,rfl,scalar_shaped ran⟩

theorem projection_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : projection records a typed op = some edges) :
    Handled records args s mem out edges (Ports records a s op) := by
  cases op <;> try contradiction
  case scalar dst fn =>
    simp only [projection] at known
    split at known <;> cases known
    obtain ⟨v,result,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    · exact ⟨⟨_,by simp only [scalar_refused result,if_true],seen⟩,fun _ => unchanged _ _⟩
    · have value := seen.scalar result
      exact ⟨seen.put dst value,fun guard => trivialWrite seen guard (fun a => omitted a value ‹_›)⟩
  case borrow dst src path =>
    simp only [projection] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    obtain ⟨root,fromSlot,projected⟩ := place_read read
    cases done
    exact ⟨seen.put dst (Fact.project (fromSlot ▸ seen.slot src) projected (.reference (seen.selected ‹_› read))),
      fun free => preserved fun a => a.replace (by simp [free.2 a])⟩
  case borrowCell dst src index =>
    simp only [projection] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain rfl | ⟨root,_,_,fromSlot,projected,rfl⟩ := resident_read ran
    · exact .no seen
    · exact ⟨seen.put dst (Fact.project (fromSlot ▸ seen.slot src) (.cell projected)
        (.reference (seen.residentOf ‹_› fromSlot projected))),fun free => preserved fun a => a.replace (by simp [free.2 a])⟩

end Vive.Core.Reference.FrameOccupancy.Composition
