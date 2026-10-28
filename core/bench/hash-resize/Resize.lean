import Vive.Values.Reference.Operations

namespace Vive.Std.HashResize
open Vive.Values Vive.Values.Reference

/-- Linear probing has room for a vacancy at every supported capacity, including
    a replacement sized to exactly the required number of live entries. -/
theorem map_spare (initial : 4 ≤ buckets) (fits : live ≤ buckets - buckets/4) :
    live < buckets := by omega

/-- Set relocation writes each packed destination once in order. The word holding
    its next link lies after the bucket heads and within the replacement owner. -/
theorem set_destination (fits : live ≤ capacity) (more : moved < live) :
    moved < capacity ∧ 2*capacity + moved < 3*capacity := by omega

/-- The actual pair of checked Reference operations used when relocating a set
    key. Hashing the key and rebuilding word metadata leave its token unchanged. -/
def relocate (policy : RunPolicy) (mem : Memory) (slots : Slots) (i j : UInt64) : Result Effect := do
  let taken ← runOp policy slots mem (.stake 0 (.lit i) 2)
  if !taken.ok then return taken
  runOp policy taken.slots taken.mem (.sput 1 (.lit j) 2)

theorem relocate_occupied (src dst : Array (Option Value)) (i j : UInt64) (key : Value)
    (original : src[i.toNat]? = some (some key)) (target : dst[j.toNat]? = some none) :
    relocate policy mem #[some (.indexed n src), some (.indexed m dst), none] i j =
      .ok ⟨true, #[some (.indexed (n-1) (src.set! i.toNat none)),
                    some (.indexed (m+1) (dst.set! j.toNat (some key))), none], mem⟩ := by
  simp [relocate, runOp, readIndexed, liveAt, readArg, original, target, bind, Except.bind, pure, Except.pure]

theorem skip_hole (src dst : Array (Option Value)) (i j : UInt64)
    (vacant : src[i.toNat]? = some none) :
    relocate policy mem #[some (.indexed n src), some (.indexed m dst), none] i j =
      .ok ⟨false, #[some (.indexed n src), some (.indexed m dst), none], mem⟩ := by
  simp [relocate, runOp, readIndexed, liveAt, readArg, vacant, bind, Except.bind, pure, Except.pure]

/-- A surviving key's destination is the number of earlier live keys. This
    remains true for an arbitrary pattern of holes. -/
theorem packed_position (left right : List (Option α)) (key : α) :
    ((left ++ some key :: right).filterMap id)[(left.filterMap id).length]? = some key := by
  simp [List.filterMap_append]

#print axioms map_spare
#print axioms set_destination
#print axioms relocate_occupied
#print axioms skip_hole
#print axioms packed_position
end Vive.Std.HashResize
