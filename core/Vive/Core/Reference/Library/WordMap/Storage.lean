-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Edit

/-! Reference primitive effects with the word-map representation. A hit
    transfers one complete bucket and adjusts the occupancy count. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t : Table} {x : Pair} {s : Slots} {j : Nat}

theorem indexed (h : liveAt s a = .ok t.storage) : readIndexed s a = .ok (t.len,t.buckets) := by
  rw [readIndexed,h]; rfl

theorem vacant (lt : i < t.width) (hole : t.at? i = none) : t.buckets[i]? = some none := by
  have le : i < t.buckets.size := by simpa using lt
  have h := t.buckets_at i
  rw [hole,getElem?_pos t.buckets i le] at h
  rw [getElem?_pos t.buckets i le]
  exact congrArg some h

theorem take (store : liveAt s a = .ok t.storage) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (hit : t.at? j = some x) :
    runOp policy s m (.stake a arg dst) = .ok ⟨true,(s.set! a (t.put j none).storage).set! dst x.record,m⟩ := by
  rw [erase_storage hit]
  simp only [runOp,indexed store,index,UInt64.toNat_ofNat_of_lt' fit,buckets_at,hit,Option.map_some,
    bind,Except.bind,pure,Except.pure]
  rfl

theorem give (store : liveAt s a = .ok t.storage) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (lt : j < t.width) (hole : t.at? j = none) (take : liveAt s item = .ok x.record) :
    runOp policy s m (.sput a arg item) = .ok ⟨true,(s.set! item none).set! a (t.put j x).storage,m⟩ := by
  rw [insert_storage lt hole]
  simp only [runOp,indexed store,index,UInt64.toNat_ofNat_of_lt' fit,vacant lt hole,take,
    bind,Except.bind,pure,Except.pure]

end Table

end Vive.Core.Reference.Library.WordMap
