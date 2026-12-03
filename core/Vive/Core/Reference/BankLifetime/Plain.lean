-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Growth
import Vive.Core.Reference.BankLifetime.Storage

namespace Vive.Core.Reference.BankLifetime
open FrameOccupancy.Composition (source_slot)

/-- These primitive forms retain each surviving top-level owner in its
    slot. Operations that extract an owner from a product need additional
    origin evidence. -/
private def sameSlot : Op → Bool
  | .scalar _ (.copy ..) | .scalar _ (.project ..) => false
  | .set .. | .countZeros .. | .bin .. | .divmod .. | .cmp .. | .boolEq .. | .select .. | .lookup ..
  | .load .. | .store .. | .openSpan .. | .clear .. | .endLoans .. | .scalar ..
  | .borrow .. | .len .. | .capacity .. | .equalViews .. | .openWindow .. | .lendOctets ..
  | .byteLoad .. | .byteStore .. | .slen .. | .scap .. | .shas .. | .openSlice .. => true
  | _ => false

def ordinary (op : Op) := sameSlot op || structural op

private theorem scalar (raw : scalarResult ss op = .ok (some v)) (allowed : sameSlot (.scalar i op)) :
    Grows old (some v) := by
  cases op <;> try contradiction
  case integer =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp (Except.ok.inj done)
    rw [← eq]; unfold integerValue; split <;> simp [Grows]
  case wordOfOctet =>
    obtain ⟨x,_,done⟩ := Result.bind_ok raw
    cases x <;> cases done
    simp [Grows]
  case octetOfWord | fromBits =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    split at done <;> cases done
    simp [Grows]
  all_goals
    repeat' obtain ⟨_,_,raw⟩ := Result.bind_ok raw
    cases raw
    simp [Grows]

private theorem store (raw : runOp policy ss m (.store i pos val) = .ok out) : Retains ss out.slots := by
  obtain ⟨old,slot,next⟩ := Result.bind_ok raw
  cases old <;> try contradiction
  obtain ⟨_,_,next⟩ := Result.bind_ok next
  obtain ⟨_,_,done⟩ := Result.bind_ok next
  split at done <;> cases done
  · exact .same _
  · exact .set (.replace (source_slot slot) (by simp [Array.set!_eq_setIfInBounds]))

private theorem rawRetains (allowed : sameSlot op = true) (raw : runOp policy ss m op = .ok out) : Retains ss out.slots := by
  cases op <;> try contradiction
  case store => exact store raw
  case scalar d f =>
    obtain ⟨v,got,done⟩ := Result.bind_ok raw
    cases v <;> cases done
    · exact .same _
    · exact .set (scalar got allowed)
  case endLoans loans =>
    cases raw
    intro i
    change Grows _ (moveArgs ss loans)[i]!
    rw [Ownership.move_at]; split <;> first | exact .same _ | simp [Grows]
  case byteStore =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact .same _
    · obtain ⟨_,_,last⟩ := Result.bind_ok done
      obtain ⟨_,_,finish⟩ := Result.bind_ok last
      cases finish; exact .same _
  case lendOctets | slen | scap =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done
    exact .set (by simp [Grows])
  case shas =>
    obtain ⟨⟨_,_⟩,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    cases done; exact .same _
  case' openSlice =>
    obtain ⟨v,_,raw⟩ := Result.bind_ok raw
    split at raw <;> try contradiction
  case' openWindow w => cases w
  all_goals
    repeat' obtain ⟨_,_,raw⟩ := Result.bind_ok raw
    try dsimp only at raw
    first
    | cases raw
    | split at raw <;> cases raw
    all_goals first
      | exact .same _
      | exact .set (by simp [Grows])
      | exact (Retains.set (by simp [Grows])).trans (.set (by simp [Grows]))

theorem retains (allowed : ordinary op = true) (raw : runOp policy ss m op = .ok out) : Retains ss out.slots :=
  (Bool.or_eq_true_iff.mp allowed).elim (fun h => rawRetains h raw) (fun h => structure_retains h raw)

end Vive.Core.Reference.BankLifetime
