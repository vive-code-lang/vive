-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ExitMasks
import Vive.Analysis.NameIndex

namespace Vive.Core

/-- The backing view can name any slot. A formal position requires a live
    argument that both exits retain. -/
structure PositionViews where
  slot : String → Option Slot
  formal : String → Bool
  live : String → Bool
  yes : String → Bool
  no : String → Bool

namespace PositionViews

@[inline] def direct (d : Proc) : PositionViews where
  slot name := d.slots.find? (·.name == name)
  formal name := d.args.any (·.name == name)
  live name := d.args.any (fun a => a.name == name && a.live)
  yes := d.yes.contains
  no := d.no.contains

@[inline] def retained (views : PositionViews) (name : String) :=
  views.live name && views.yes name && views.no name

@[noinline] private def indexed (d : Proc) (width : Nat) : PositionViews :=
  Analysis.withMembers width (d.args.map (·.name)) fun formal =>
  d.withExitMasks width fun yes no =>
    -- A wide ordinary signature still queries formals and exits.
    -- Only slots with origins query the backing view and its entry state.
    if d.args.any (·.origins.isSome) || d.locals.any (·.origins.isSome) then
      Analysis.withMembers width ((d.args.filter (·.live)).map (·.name)) fun live =>
        ⟨(Analysis.NameIndex.first (·.name) d.slots).get,formal,live,yes,no⟩
    else {direct d with formal, yes, no}

/-- Keep first-match lookup and the independent existence of a live argument.
    Even duplicate names before declaration admission preserve both answers. -/
private theorem indexed_eq (d : Proc) (width : Nat) : indexed d width = direct d := by
  unfold indexed direct Analysis.withMembers Proc.withExitMasks Proc.withExitMask
  dsimp only [Analysis.withMembers,Analysis.NameIndex.first]
  split <;> congr 1 <;> funext n <;> apply Bool.eq_iff_iff.mpr <;>
    simp [List.any_eq_true,and_left_comm,and_comm,and_assoc]

/-- Share the frame and both exit masks across a batch of position checks. -/
abbrev withViews (d : Proc) (_width : Nat) (read : PositionViews → α) := read (direct d)

@[inline] private def withIndex (d : Proc) (width : Nat) (read : PositionViews → α) :=
  if width ≤ 32 then read (direct d) else read (indexed d width)

@[csimp] private theorem withViews_eq : @withViews = @withIndex := by
  funext α d width read
  simp [withIndex,indexed_eq,withViews]

def prepare (d : Proc) (width : Nat) := withViews d width id

end PositionViews
end Vive.Core
