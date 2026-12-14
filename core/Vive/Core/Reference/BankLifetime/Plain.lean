-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Access
import Vive.Core.Reference.BankLifetime.Growth
import Vive.Core.Reference.BankLifetime.Storage

namespace Vive.Core.Reference.BankLifetime
open FrameOccupancy.Composition (source_slot)

private theorem scalar (raw : scalarResult ss op = .ok (some v)) (allowed : sameSlot (.scalar i op)) :
    nonOwner (some v) := by
  cases op <;> try contradiction
  case integer | toInt =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    try obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,eq⟩ := Option.map_eq_some.mp (Except.ok.inj done)
    rw [← eq]; unfold integerValue; split <;> rfl
  case wordOfOctet =>
    obtain ⟨x,_,done⟩ := Result.bind_ok raw
    cases x <;> cases done
    rfl
  case octetOfWord | fromBits =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    split at done <;> cases done
    rfl
  all_goals
    repeat' obtain ⟨_,_,raw⟩ := Result.bind_ok raw
    cases raw
    rfl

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
    · exact .write (scalar got allowed)
  case endLoans loans =>
    cases raw
    exact .erased _
  case byteStore =>
    obtain ⟨_,_,_,_,_,_,eq⟩ := RepeatedStores.store_frame raw
    rw [eq]
    exact .same _
  case' openWindow w => cases w
  all_goals
    simp only [runOp] at raw
    repeat' first
      | obtain ⟨_,_,raw⟩ := Result.bind_ok raw
      | split at raw
      | cases raw <;> (with_reducible first | apply Retains.same | apply Retains.write | apply Retains.write_two) <;> rfl

theorem retains (allowed : ordinary op = true) (raw : runOp policy ss m op = .ok out) : Retains ss out.slots :=
  (Bool.or_eq_true_iff.mp allowed).elim (fun h => rawRetains h raw) (fun h => structure_retains h raw)

end Vive.Core.Reference.BankLifetime
