-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Links
import Vive.BitMask

/-! Traverse a relation represented by adjacency lists, recording both
    discovered indices and pending indices as bit sets. -/
namespace Vive.Analysis.BitClosure

structure State where
  seen : BitMask
  pending : BitMask

@[inline] def lowest (x : Nat) := x - (x &&& (x-1))

@[inline] def State.discover (s : State) (i : Nat) : State :=
  if s.seen.contains i then s
  else
    let bit := BitMask.bit i
    ⟨s.seen ||| bit,s.pending ||| bit⟩

@[inline] def State.advance (ps : Links) (s : State) : State :=
  let bit := lowest s.pending
  (ps.neighbors bit.log2).foldl State.discover {s with pending := s.pending - bit}

def walk (ps : Links) (s : State) : Nat :=
  if s.pending == 0 then s.seen else walk ps (s.advance ps)
partial_fixpoint

/-- Schedule an index on its first discovery. This includes the seed
    indices, so a cycle that leads back into the seed is visited once. -/
def close (ps : Links) (seed : Nat) : Nat := walk ps ⟨seed,seed⟩

end Vive.Analysis.BitClosure
