-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Equal
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.VectorDedup.Natural.Runs

/-! Equal keys can belong to different allocations. Keep the first key
    of each run and record the later duplicates in release order. -/
namespace Vive.Core.Reference.Library.VectorDedup.Owners
open OwnerKey (Key)

structure Input where
  keys : List Key
  fits : keys.length < UInt64.size
  cap : Nat
  mem : Memory
  policy : RunPolicy

abbrev run := Natural.runs Key.same

def residents (xs : List Key) : Array Value := (xs.map Key.owner).toArray
abbrev settle := Natural.settle Key.owner
def size (xs : List Key) := (xs.map (fun x => 1+x.cells.size)).sum

def spec (r : Input) : Adapter.Call :=
  let out := run r.keys
  ⟨#[some (.buffer r.cap (residents r.keys))],r.mem,r.policy,size r.keys,true,
    #[some (.buffer r.cap (residents out.kept))],settle r.mem out.released⟩

theorem contents (xs : List Key) :
    (run xs).kept.map (fun x => x.cells.toList) = (xs.map (fun x => x.cells.toList)).eraseReps := by
  apply Natural.contents
  intro x y
  apply Bool.eq_iff_iff.mpr
  simp [Key.same]

theorem accounted (xs : List Key) : ((run xs).kept ++ (run xs).released).Perm xs :=
  Natural.accounted Key.same xs

theorem releases (m : Memory) (xs : List Key) :
    (settle m xs).released.toList = m.released.toList ++ xs.map Key.id := by
  induction xs generalizing m with
  | nil => simp [settle,Natural.settle]
  | cons x xs ih =>
    change (settle (Reference.release x.owner m) xs).released.toList = _
    rw [ih]
    simp [Key.owner,Reference.release]

end Vive.Core.Reference.Library.VectorDedup.Owners
