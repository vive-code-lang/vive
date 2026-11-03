import Vive.Core.Optimize.Loops.Select

open Vive.Core.Loops

private def offer (entry : Nat) (kind : Kind) (members : List Nat)
    (work : Nat) (growth : Int := 0) (targets : List Target := [.c,.rust]) : Offer :=
  ⟨entry,kind,members.toArray,targets,⟨work,0,growth⟩,0⟩

-- Two cheaper child schedules together beat the more expensive outer choice.
private def children := #[
  offer 0 .affine [0,1,2,3] 7,
  offer 0 .ordered [0,1] 4,
  offer 2 .lanes [2,3] 4]
private def picked := choose (Array.range 4) .c .speed children
#guard picked.kindAt? 0 == some .ordered && picked.kindAt? 2 == some .lanes
#guard picked.dispositionAt 0 == .overlap && picked.covered 3

-- A fused candidate competes against its children; target and size choices use
-- the same eligible operations with different costs and capabilities.
private def fused := children.push (offer 0 .affine [0,1,2,3] 10 5 [.c])
#guard (choose (Array.range 4) .c .speed fused).kindAt? 0 == some .affine
#guard (choose (Array.range 4) .rust .speed fused).dispositionAt 3 == .target
#guard (choose (Array.range 4) .c .size fused).kindAt? 0 == some .ordered
#guard (choose (Array.range 4) .c .speed fused (fun o => o.kind != .affine)).dispositionAt 3 == .unavailable

-- An oversized clone cannot displace a legal compact alternative at the same entry.
private def expensive := #[offer 0 .affine [0,1] 100 9, offer 0 .ordered [0,1] 5 1]
#guard (choose (Array.range 2) .c .speed expensive).dispositionAt 0 == .budget
#guard (choose (Array.range 2) .c .speed expensive).kindAt? 0 == some .ordered
