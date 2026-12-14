-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Encode
import ViveProofs.Objects.Memory

namespace ViveProofs.Objects
open Vive.Core Reference

private theorem law (ok : ObjectCodec.ordered s) : Law s where
  localRead := fun same => ObjectCodec.read_same ok fun i hit =>
    same i (by have := hit.inside; omega)
  copy read fit := by
    have stored := ObjectCodec.ordered_write ok (ObjectCodec.read_form read).representable fit
    refine ⟨ObjectCodec.Stored.decoded stored.image,fun pos outside => stored.frame pos ?_⟩
    intro hit
    have := hit.inside
    omega

/-- Inspect actual offsets, including products nested in arrays. -/
@[inline] def inspect (s : ObjectShape) : Option (PLift (Law s)) :=
  if ok : ObjectCodec.aligned s then some ⟨law (ObjectCodec.aligned_ordered ok)⟩
  else if ok : ObjectCodec.ordered s then some ⟨law ok⟩
  else none

theorem inspected {s : ObjectShape} (ok : ObjectCodec.aligned s) : (inspect s).isSome := by
  simp [inspect,ok]

theorem lawful {s : ObjectShape} (ok : ObjectCodec.aligned s) : Law s :=
  law (ObjectCodec.aligned_ordered ok)

end ViveProofs.Objects
