-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Sequence
import ViveProofs.Inference.Bodies.Conversions.Conflict

/-! The complete shared solver selects defaults across
    all procedure bodies after collecting every
    equality, then checks the ordered requirements. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

def Admissible (prior : World → Prop) (policy : Policy World Unit) (env : TypeEnv) := Principal prior policy env ()

theorem closes (h : Builds q law ws) (start : FreshBody q) :
    (∃ rows z, Group.solve ws q = .ok rows z) ↔ Admissible (Inference.Alternatives q (world q)) (language law ws.toList) q.env := by
  have r := ignore_map (fun _ => ()) h
  change Describes (unchanged Unit) _ _ _ _ .group at r
  exact Group.masked.symm.trans (r.close_result start)

theorem solve_iff (p : Profile lang q ws) (start : FreshBody q) :
    (∃ rows z, Group.solve ws q = .ok rows z) ↔
      Admissible (Inference.Alternatives q (world q)) (language (effective lang.target q) ws.toList) q.env :=
  closes (generates p) start

theorem incompatible (p : Profile lang q ws) (start : FreshBody q)
    (c : Conflict (possible (Inference.Alternatives q (world q)) (language (effective lang.target q) ws.toList)) i j t u) :
    ¬(∃ rows z, Group.solve ws q = .ok rows z) :=
  fun h => c.impossible ((solve_iff p start).mp h)

end ViveProofs.Inference.Bodies.Conversions.Groups
