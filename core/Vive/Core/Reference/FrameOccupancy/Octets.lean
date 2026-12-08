-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Storage
import Vive.Core.Reference.ElementLoan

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
    obtain ⟨_,_,_,_,same | ⟨editable,_,_,_,_,rfl⟩⟩ := ElementLoan.returned read
    · simpa only [Edges.observed,↓reduceIte,same.2] using seen
    · have typed : a[src]! = .data (.buffer .octet) := by simpa [editable] using will
      exact seen.update typed (.buffer (by
        intro b hit; obtain ⟨n,_,rfl⟩ := Array.mem_map.mp hit; exact .octet))

end Vive.Core.Reference.FrameOccupancy.Composition
