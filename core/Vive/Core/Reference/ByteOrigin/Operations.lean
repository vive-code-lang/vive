-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Products
import Vive.Core.Reference.ByteOrigin.Host
import Vive.Core.Reference.ByteOrigin.Scales

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (source_slot)
variable {s : Slots} {i : Nat}

private theorem pathsRaw (selected : plainRoute p q out.ok i op = some ids) (ran : runOp policy s m op = .ok out) :
    Routed s out.slots i ids := by
  unfold plainRoute at selected
  split at selected
  · cases selected; exact .reborrow ran
  · cases selected; exact .copy ran
  · cases selected; exact .hostTable ran
  · cases selected; exact .openSlice ran
  · cases selected; exact .hostField ran
  · cases selected; exact .hostGet ran
  · cases selected; cases ran; exact .ended _ _ _
  · cases selected; cases ran; exact .cleared _ _ _
  · obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done; cases selected; exact .cleared _ _ _
  · obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases done; cases selected; exact .move (source_slot read)
  · cases selected; exact .window ran
  · cases selected; exact .pack ran
  · cases selected; exact .inject ran
  · cases selected; exact .unpack ran
  · cases selected; exact .caseOf ran
  · split at selected <;> cases selected
    rename_i permit
    exact .kept (Interleaving.Schedule.primitive_kept permit ran)

theorem paths [Measure] (selected : routed p q out.ok i op = some ids) (ran : runOp policy s m op = .ok out) :
    ScaledRoute p q s out.slots i ids := by
  unfold routed at selected
  split at selected
  · split at selected <;> cases selected
    rename_i fit
    exact .narrowed fit.1 fit.2 (Interleaving.Objects.viewed ran).narrowed
  · split at selected <;> cases selected
    rename_i fit
    exact .narrowed fit.1 fit.2.1 (Interleaving.Objects.selected ran fit.2.2).narrowed
  · obtain ⟨route, fits⟩ := Option.filter_eq_some.mp selected
    exact (pathsRaw route ran).scales fits

end Vive.Core.Reference.ByteOrigin
