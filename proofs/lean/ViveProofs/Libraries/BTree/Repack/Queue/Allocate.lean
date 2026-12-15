-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Queue.Prepared

namespace ViveProofs.Libraries.BTree.Repack.Queue

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

variable (t : Size a (h+1) n)

theorem worker (g : Layout q) (x : Source) (sp : Space w a top n) (digit : 10^(h+1) < UInt64.size)
    (saved : next < UInt64.size) (len : n < UInt64.size)
    (more : ∀ z, Prepared t w z top next t.keys → z.map (a+10+t.keys) = address top t.keys →
      Runs p pol q m P 11 (x.active z (address top t.width) k
        (prior a next t.keys) (address top t.keys) (t.len t.keys) h)) :
    Runs p pol q m P 11 (x.active w top k next a n (h+1)) := by
  have prepare (left : Nat) : ∀ z i, i+left=t.keys → Prepared t w z top next i →
      Runs p pol q m P 54 (queue t x z top k next i) := by
    induction left with
    | zero =>
      intro z i eq ready
      have : i = t.keys := by omega
      subst i
      obtain ⟨end_,edge⟩ := ready.last sp
      exact last t g x (sp.move ready.size) (more _ end_ edge)
    | succ left ih =>
      intro z i eq ready
      have inside : i < t.keys := by omega
      exact next_ t g x (sp.move ready.size) inside
        (ih _ (i+1) (by omega) (ready.step sp inside digit saved))
  exact split g x t sp digit len (prepare t.keys _ 0 (by omega) (Prepared.init t sp))

end ViveProofs.Libraries.BTree.Repack.Queue
