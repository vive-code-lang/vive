-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.HostTable
import Vive.Core.Reference.ByteOrigin.Route

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (source_slot)
variable {s : Slots} {src dst i : Nat}

private theorem same : Routed s s i (sources dst src i) := by
  intro v seen
  refine ⟨i,?_,.same seen⟩
  unfold sources; split <;> simp

private theorem derived (from_ : ∀ v, Contains item v → Derived s[src]! v) :
    Routed s (s.set! dst (some item)) i (sources dst src i) := by
  intro v seen
  rcases seen.set with ⟨target,read⟩|⟨other,old⟩
  · exact ⟨src,by simp [sources,target],from_ v read.spec⟩
  · exact ⟨i,by simp [sources,other],.same old⟩

theorem Routed.copy (raw : runOp policy s m (.scalar dst (.copy src)) = .ok out) :
    Routed s out.slots i (sources dst src i) := by
  obtain ⟨_,ran,done⟩ := Result.bind_ok raw
  obtain ⟨_,read,stored⟩ := Result.bind_ok ran
  cases stored; cases done
  exact derived (fun _ inside => .same ⟨_,source_slot read,inside⟩)

theorem Routed.hostTable (raw : runOp policy s m (.host (.table dst home rows)) = .ok out) :
    Routed s out.slots i (if i = dst then rows else [i]) := by
  obtain ⟨vs,cells,rfl⟩ := HostTable.issued raw
  intro view here
  rcases here.set with ⟨target,current⟩|⟨other,old⟩
  · cases current.spec with
    | slice hit _ _ inner =>
      obtain ⟨j,mem,read⟩ := Result.mapM_produced cells (List.mem_of_getElem? (by simpa using hit))
      exact ⟨j,by simpa [target] using mem,.same ⟨_,source_slot read,inner⟩⟩
  · exact ⟨i,by simp [other],.same old⟩

theorem Routed.hostField (raw : runOp policy s m (.host (.field dst src nominal field index)) = .ok out) :
    Routed s out.slots i (sources dst src i) := by
  obtain ⟨⟨_,_⟩,get,done⟩ := Result.bind_ok raw
  obtain ⟨parent,at_,lookup⟩ := Result.bind_ok get
  split at lookup <;> try contradiction
  split at lookup <;> try contradiction
  rename_i field_ found
  cases lookup; cases done
  exact derived (fun _ inside => .same ⟨_,source_slot at_,.ref (.field (List.mem_of_getElem? found) inside)⟩)

private theorem member {xs : Array Value} {j : Nat} (seen : Contains xs[j]! v) : xs[j]? = some xs[j]! := by
  by_cases bound : j < xs.size
  · rw [getElem!_pos xs j bound,getElem?_pos xs j bound]
  · rw [getElem!_neg xs j bound] at seen; cases seen

theorem Routed.hostGet (raw : runOp policy s m (.host (.get dst src index)) = .ok out) :
    Routed s out.slots i (sources dst src i) := by
  obtain ⟨⟨_,_⟩,get,done⟩ := Result.bind_ok raw
  obtain ⟨parent,at_,lookup⟩ := Result.bind_ok get
  split at lookup <;> try contradiction
  obtain ⟨pos,_,fetch⟩ := Result.bind_ok lookup
  dsimp only at fetch
  split at fetch
  · cases fetch; cases done; exact same
  · cases fetch; cases done
    apply derived
    intro v inside
    exact .same ⟨_,source_slot at_,.slice (member inside) (by omega) (by omega) inside⟩

theorem Routed.object {repr : ObjectShape.Layout} (width : 0 < repr.size)
    (raw : runOp policy s m (.object (.view dst src first count ⟨repr,.fromBytes⟩)) = .ok out) :
    Routed s out.slots i (sources dst src i) := by
  rcases Interleaving.Objects.openedRange raw with eq|⟨parent,child,read,put,region,lower,upper⟩
  · rw [eq]; exact same
  change child.start + child.length * repr.size ≤ parent.start + parent.length * 1 at upper
  rw [put]
  apply derived
  intro v seen
  cases seen
  have bound : child.length ≤ child.length * repr.size := by simpa using Nat.mul_le_mul_left child.length width
  exact ⟨parent,Present.here (readView read),⟨region,lower,by simp only [extent_one]; omega⟩⟩

end Vive.Core.Reference.ByteOrigin
