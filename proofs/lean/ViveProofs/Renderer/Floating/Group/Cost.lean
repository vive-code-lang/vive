-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Leave

/-!
# One-step costs in a forward group

A suspended frame reserves the budget following its call
instruction. Entering a child spends at least one unit of the
current weight, and the returning caller fits inside its reserve.
Every active frame in a forward group has positive remaining
budget. These inequalities account for both call and return steps.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Member Bridge Image)
open Native.FloatingC.Group (remaining)

variable {p : Checked} {u : Vive.C.TranslationUnit} {links : Native.FloatingC.Group.Links p u} {f : Member p u} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc j : Nat} {s : Slots} {store : Store}
variable {img : Image p name sym u links}

open Native.FloatingC.Group (future charge child continuation)

abbrev budget (img : Image p name sym u links) (f : Member p u) := remaining img.weights f
abbrev reserve (img : Image p name sym u links) (b : Bridge p u) := future img.weights b.caller b.pc

theorem positive (fwd : img.Forward) (member : f ∈ img.members) (here : Here f pc s store) :
    0 < budget img f pc := by
  have enough := fwd f member pc here.listed
  unfold charge at enough
  unfold budget
  omega

theorem drops (fwd : img.Forward) (member : f ∈ img.members) (here : Here f pc s store)
    (fetch : f.proc.code[pc]? = some ins) (edge : j ∈ Instr.successors ins) :
    budget img f j < budget img f pc := by
  have room := continuation img.weights fetch edge
  have enough := fwd f member pc here.listed
  unfold charge at enough
  unfold budget
  omega

theorem child_cost (fwd : img.Forward) (caller : b.caller ∈ img.members)
    (parent : Here b.caller b.pc s store) (fetch : b.Source) (valid : b.Valid claims) :
    budget img b.callee 0 + reserve img b < budget img b.caller b.pc := by
  have enough := fwd _ caller _ parent.listed
  simp only [charge, child, fetch, ← valid.1] at enough
  change 1 + budget img b.callee 0 + reserve img b ≤ budget img b.caller b.pc at enough
  omega

theorem parent_cost (img : Image p name sym u links) (fetch : b.Source) (ok : Bool) :
    budget img b.caller (b.resume ok) ≤ reserve img b := by
  apply continuation img.weights (site fetch)
  have both : (operation b).canTakeFailure = true := rfl
  cases ok <;> simp [Instr.successors, Instr.edges, both, Bridge.resume]

end ViveProofs.Renderer.Floating.Group
